//! The types that the formulas of a contract name: those its quantifiers range over, those of the
//! values it makes itself, which no value of the code has, and those `==` compares. They are found
//! through the predicates and logic functions it calls, and the laws it may use of a predicate at a
//! type parameter.

use std::collections::HashSet;

use rustc_data_structures::fx::FxIndexSet;
use rustc_hir::def::Res;
use rustc_hir::intravisit::{self, Visitor};
use rustc_middle::hir::nested_filter;
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};

use super::FnAt;
use crate::analyze::{self, annot, Analyzer};

/// What the body of a formula function names, over its own type parameters, the closures in it
/// included.
struct Named<'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx mir_ty::TypeckResults<'tcx>,
    tys: Vec<mir_ty::Ty<'tcx>>,
    fns: Vec<FnAt<'tcx>>,
}

impl<'tcx> Named<'tcx> {
    fn in_body_of(tcx: TyCtxt<'tcx>, formula_fn: LocalDefId) -> Self {
        let mut named = Named {
            tcx,
            typeck: tcx.typeck(formula_fn),
            tys: Vec::new(),
            fns: Vec::new(),
        };
        if let Some(body) = tcx.hir_maybe_body_owned_by(formula_fn) {
            named.visit_expr(body.value);
        }
        named
    }
}

impl<'tcx> Visitor<'tcx> for Named<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx rustc_hir::Expr<'tcx>) {
        use rustc_hir::ExprKind;

        // An anonymous constant (`W<{ N + 1 }>`) is type checked on its own.
        let Some(ty) = self.typeck.node_type_opt(expr.hir_id) else {
            return;
        };
        match &expr.kind {
            ExprKind::Closure(closure) => {
                let params = self.tcx.hir_body(closure.body).params;
                let tys = params.iter().map(|param| self.typeck.pat_ty(param.pat));
                self.tys.extend(tys);
            }
            ExprKind::Path(path) => match *ty.kind() {
                mir_ty::TyKind::FnDef(def_id, args) => self.fns.push((def_id, args)),
                _ if matches!(self.typeck.qpath_res(path, expr.hir_id), Res::Local(_)) => {}
                _ => self.tys.push(ty),
            },
            ExprKind::Struct(..) => self.tys.push(ty),
            ExprKind::MethodCall(..) => {
                let method = self.typeck.type_dependent_def_id(expr.hir_id);
                let args = self.typeck.node_args(expr.hir_id);
                self.fns.extend(method.map(|method| (method, args)));
            }
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }
}

/// The types that contracts read by `owner` name, over its type parameters.
pub(super) struct FormulaTys<'a, 'tcx> {
    analyzer: &'a Analyzer<'tcx>,
    owner: DefId,
    visited: HashSet<FnAt<'tcx>>,
    tys: FxIndexSet<mir_ty::Ty<'tcx>>,
}

impl<'a, 'tcx> FormulaTys<'a, 'tcx> {
    /// The types that the contracts of `fns` name, each function at its generic arguments over the
    /// type parameters of `owner`.
    pub(super) fn of_contracts(
        analyzer: &'a Analyzer<'tcx>,
        owner: DefId,
        fns: Vec<FnAt<'tcx>>,
    ) -> FxIndexSet<mir_ty::Ty<'tcx>> {
        let mut found = FormulaTys {
            analyzer,
            owner,
            visited: HashSet::new(),
            tys: FxIndexSet::default(),
        };
        for function in fns {
            found.add_contract(function);
        }
        found.tys
    }

    /// Whether `function` is not looked at yet and may name a type that depends on the instance.
    fn is_new(&mut self, function: FnAt<'tcx>) -> bool {
        use mir_ty::TypeVisitableExt as _;

        function.1.has_param() && self.visited.insert(function)
    }

    /// Adds the types of the contract `function` has: its own, or that of the trait's method.
    fn add_contract(&mut self, function: FnAt<'tcx>) {
        if !self.is_new(function) {
            return;
        }
        let (def_id, args) = function;
        let (analyzer, tcx) = (self.analyzer, self.analyzer.tcx);
        let item = tcx.opt_associated_item(def_id);
        let trait_item = item.and_then(|item| item.trait_item_def_id);
        let trait_args = analyze::trait_item_args(tcx, def_id, args, self.owner);
        if let Some(trait_method) = trait_item.zip(trait_args) {
            self.add_contract(trait_method);
        }
        let Some((spec, args)) = analyzer.covering_contract(def_id, args, self.owner) else {
            return;
        };
        for (formula_fn, path_args) in analyzer.contract_formula_paths(spec) {
            let args = analyzer.marker_path_args(spec, path_args, args);
            self.add_formula_fn((formula_fn, args));
        }
    }

    fn add_formula_fn(&mut self, function: FnAt<'tcx>) {
        let (def_id, args) = function;
        let Some(formula_fn) = def_id.as_local().filter(|_| self.is_new(function)) else {
            return;
        };
        let named = Named::in_body_of(self.analyzer.tcx, formula_fn);
        for ty in named.tys {
            let ty = self.at_owner(ty, args);
            self.tys.insert(ty);
        }
        for (def_id, fn_args) in named.fns {
            let fn_args = self.at_owner(fn_args, args);
            self.add_fn((def_id, fn_args));
        }
    }

    /// `value`, of a def at `args`, over the owner's type parameters.
    fn at_owner<T>(&self, value: T, args: mir_ty::GenericArgsRef<'tcx>) -> T
    where
        T: mir_ty::TypeFoldable<TyCtxt<'tcx>>,
    {
        let tcx = self.analyzer.tcx;
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, self.owner);
        let value = mir_ty::EarlyBinder::bind(value).instantiate(tcx, args);
        analyze::normalize(tcx, typing_env, value)
    }

    /// Adds the types of a function that a formula names, and of those its generic arguments name,
    /// as `post!(f, ..)` does. The type of its result is read off its signature: where the formula
    /// stands, rustc has replaced `<W<U> as Model>::Ty` by the one that holds for `U: Model`.
    fn add_fn(&mut self, (def_id, args): FnAt<'tcx>) {
        let (analyzer, tcx) = (self.analyzer, self.analyzer.tcx);
        // `a == b` compares the models of its operands.
        if Some(def_id) == analyzer.def_ids().log_eq_args() {
            return self.tys.extend(args.types());
        }
        let sig = tcx.fn_sig(def_id).skip_binder();
        let result = tcx.instantiate_bound_regions_with_erased(sig.output());
        let result = self.at_owner(result, args);
        self.tys.insert(result);
        for ty in args.types().flat_map(|ty| ty.walk()) {
            if let Some(mir_ty::TyKind::FnDef(def_id, args)) = ty.as_type().map(|ty| ty.kind()) {
                self.add_contract((*def_id, args));
            }
        }
        let markers = [annot::predicate_path(), annot::logic_path()];
        if !markers
            .iter()
            .any(|path| annot::has_thrust_attr(tcx, def_id, path))
        {
            return self.add_contract((def_id, args));
        }
        if let Some(instance) = analyzer.resolve_formula_fn(def_id, args, self.owner) {
            return self.add_formula_fn((instance.def_id(), instance.args));
        }
        let Some(trait_def_id) = tcx.trait_of_assoc(def_id) else {
            return;
        };
        let trait_args = args.truncate_to(tcx, tcx.generics_of(trait_def_id));
        let laws = analyzer.trait_laws.borrow().get(&trait_def_id).cloned();
        for law in laws.into_iter().flatten() {
            let erased = |_: &mir_ty::GenericParamDef, _: &_| tcx.lifetimes.re_erased.into();
            self.add_contract((law, trait_args.extend_to(tcx, law, erased)));
        }
    }
}
