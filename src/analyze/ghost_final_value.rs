//! Keeps a ghost value from deciding the final value of a `&mut` by that final value itself.
//!
//! The program can store a ghost value through a borrow that the ghost's term names, and the final
//! value of the borrow is then made of what is stored. Two rules keep it from being made of
//! itself, which nothing satisfies, so that everything after the store would hold:
//!
//! - The term of a `ghost!`, and the formula of a `choose!`, read no final value
//!   ([`analyze::Analyzer::reject_final_value_read`]): `*r = ghost!(!r + 1)` would make `!r` one
//!   more than `!r`. A term may keep a whole `&mut`, whose final value it then does not read.
//! - No enum holds itself through a ghost and a `&mut`
//!   ([`analyze::Analyzer::reject_ghost_of_own_borrow`]): `*r = L::Cons(ghost!(r))` would make `!r`
//!   a value with `!r` inside. In any other type, what a ghost keeps inside the value of a borrow
//!   is a borrow of a strictly smaller type.
//!
//! Creusot allows neither `^` nor a `#[logic(prophetic)]` function in `snapshot!`, and Verus no
//! prophetic value in `Ghost(..)`. Unlike theirs, a predicate or logic function that reads a final
//! value is not declared so: its body is read here, at the type arguments of the call. A trait's
//! item at a type parameter stands for the items of all the impls that the parameter's bounds
//! leave possible in the crate, as in [`super::derived_pred`].

use std::collections::HashSet;

use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{BinOpKind, Expr, ExprKind, UnOp};
use rustc_infer::infer::TyCtxtInferExt as _;
use rustc_middle::hir::nested_filter;
use rustc_middle::ty::{self as mir_ty, TyCtxt, TypeVisitableExt as _};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::{Span, DUMMY_SP};
use rustc_trait_selection::traits::{Obligation, ObligationCause, ObligationCtxt};

use crate::analyze;
use crate::analyze::annot_fn::peel_wrappers;
use crate::analyze::basic_block::FormulaMarker;
use crate::refine::TypeBuilder;

/// How many predicates and logic functions the search follows from one `ghost!` before it gives up
/// and refuses it: the instances of a polymorphically recursive one never end.
const MAX_FOLLOWED: usize = 1024;

/// A formula function, or a function whose contract a formula names, at `generic_args`, which are
/// written in the type parameters of `owner`.
struct SpecFnInstance<'tcx> {
    def_id: DefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    owner: DefId,
    /// The expression that gives its value; `None` for a function without a body in the
    /// specification language (raw SMT-LIB2, a derived predicate, a function of the program).
    body: Option<&'tcx Expr<'tcx>>,
    /// The calls it is reached through from the `ghost!`, the outermost first.
    calls: Vec<Span>,
}

/// An expression that reads a final value, or may read one, and how.
struct FinalValueRead {
    span: Span,
    how: String,
}

impl<'tcx> analyze::Analyzer<'tcx> {
    /// Stops if the term of a `ghost!`, or the formula of a `choose!`, reads the final value of a
    /// `&mut`, itself or in a predicate or logic function it calls. `formula_fn` is the formula
    /// function of the marker call, at `generic_args`, in the body of `owner`.
    pub fn reject_final_value_read(
        &self,
        marker: FormulaMarker,
        formula_fn: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner: DefId,
    ) {
        let body = self.tcx.hir_body_owned_by(formula_fn).value;
        let (what, body) = match marker {
            FormulaMarker::Ghost => ("ghost!", ghost_term(body)),
            FormulaMarker::Choose => ("choose!", chosen_formula(body)),
            FormulaMarker::Assert | FormulaMarker::Assume => {
                unreachable!("a statement gives the program no value")
            }
        };
        let Some((calls, read)) = self.final_value_read(SpecFnInstance {
            def_id: formula_fn.to_def_id(),
            generic_args,
            owner,
            body: Some(body),
            calls: Vec::new(),
        }) else {
            return;
        };
        let mut diag = self.tcx.dcx().struct_span_fatal(
            body.span,
            format!(
                "this `{what}` reads the final value of a `&mut`, which would be defined by itself \
                 if the ghost value were stored through that borrow"
            ),
        );
        for call in calls {
            diag.span_note(call, "it is read in what this calls");
        }
        diag.span_note(read.span, read.how);
        diag.help(
            "after the last use of a borrow `r`, the final value is `*r`, and the value of the \
             variable it borrows; contracts, invariants and `proof_assert!` may read `!r`",
        );
        diag.emit()
    }

    /// Stops if the enum type `ty` holds itself through a `Ghost` and a `&mut`, in either order.
    pub fn reject_ghost_of_own_borrow(
        &self,
        ty: mir_ty::Ty<'tcx>,
        type_builder: &TypeBuilder<'tcx>,
    ) {
        if self.enums_without_own_ghost.borrow().contains(&ty) {
            return;
        }
        let held = type_builder.specified_parts(ty);
        let holds_itself_through = |is_link: fn(&TypeBuilder<'tcx>, mir_ty::Ty<'tcx>) -> bool| {
            held.iter().any(|part| {
                is_link(type_builder, *part) && type_builder.specified_parts(*part).contains(&ty)
            })
        };
        if holds_itself_through(TypeBuilder::is_ghost)
            && holds_itself_through(TypeBuilder::has_final_value)
        {
            let span = ty
                .ty_adt_def()
                .map_or(DUMMY_SP, |adt| self.tcx.def_span(adt.did()));
            self.tcx.dcx().span_fatal(
                span,
                format!(
                    "`{ty}` holds itself through a `Ghost` and a `&mut`: a ghost of a borrow of \
                     it, stored through that borrow, would make the final value a part of itself"
                ),
            );
        }
        self.enums_without_own_ghost.borrow_mut().insert(ty);
    }

    /// The first final value found read by `root` or by what it calls, with the calls that lead
    /// there.
    fn final_value_read(&self, root: SpecFnInstance<'tcx>) -> Option<(Vec<Span>, FinalValueRead)> {
        let mut pending = vec![root];
        let mut seen = HashSet::new();
        while let Some(instance) = pending.pop() {
            if !seen.insert((instance.def_id, instance.generic_args, instance.owner)) {
                continue;
            }
            let read = match instance.body.filter(|_| seen.len() <= MAX_FOLLOWED) {
                Some(body) => {
                    let mut search = BodySearch::new(self, &instance);
                    search.visit_expr(body);
                    pending.extend(search.called);
                    search.read
                }
                None => self.read_by_unknown_body(&instance),
            };
            if let Some(read) = read {
                return Some((instance.calls, read));
            }
        }
        None
    }

    /// What `instance` says may depend on the final value of any `&mut` in its signature.
    fn read_by_unknown_body(&self, instance: &SpecFnInstance<'tcx>) -> Option<FinalValueRead> {
        let tcx = self.tcx;
        let sig = tcx
            .fn_sig(instance.def_id)
            .instantiate(tcx, instance.generic_args);
        let sig = tcx.instantiate_bound_regions_with_erased(sig);
        let type_builder = self.type_builder(self.def_ids(), instance.owner);
        let ty = sig
            .inputs_and_output
            .iter()
            .find(|ty| type_builder.may_hold_final_value(*ty))?;
        Some(FinalValueRead {
            span: tcx.def_span(instance.def_id),
            how: format!(
                "what this says of a value of type `{ty}`, which may hold a `&mut`, may depend on \
                 its final value"
            ),
        })
    }

    /// The definitions a call of `def_id` at `generic_args` in `caller`, at `span`, may stand for:
    /// the one it resolves to, or, at a type parameter, the item's in the trait and in every impl.
    fn called_spec_fns(
        &self,
        caller: &SpecFnInstance<'tcx>,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        span: Span,
    ) -> Vec<SpecFnInstance<'tcx>> {
        let tcx = self.tcx;
        let instance = |def_id: DefId, generic_args, owner| SpecFnInstance {
            def_id,
            generic_args,
            owner,
            body: def_id
                .as_local()
                .filter(|def_id| self.is_formula_fn(*def_id))
                .map(|def_id| tcx.hir_body_owned_by(def_id).value),
            calls: caller.calls.iter().copied().chain([span]).collect(),
        };
        let typing_env =
            analyze::predicate_typing_env(tcx, caller.owner, self.def_ids().model_ty());
        let resolved = mir_ty::Instance::try_resolve(tcx, typing_env, def_id, generic_args)
            .ok()
            .flatten()
            .filter(|resolved| !matches!(resolved.def, mir_ty::InstanceKind::Virtual(..)));
        if let Some(resolved) = resolved {
            return vec![instance(resolved.def_id(), resolved.args, caller.owner)];
        }
        let trait_def_id = tcx
            .trait_of_assoc(def_id)
            .expect("only a trait's item stands for several definitions");
        let trait_ref = mir_ty::TraitRef::from_assoc(tcx, trait_def_id, generic_args);
        let reached = self.impls_reached(trait_ref, caller.owner);
        let in_impls = reached.into_iter().filter_map(|(impl_def_id, impl_args)| {
            let item = *tcx.impl_item_implementor_ids(impl_def_id).get(&def_id)?;
            // An operation on models, such as `Ghost`'s `deref`, has no contract to name.
            if analyze::annot::has_thrust_attr(tcx, item, &analyze::annot::model_operation_path()) {
                return None;
            }
            let args = mir_ty::GenericArgs::identity_for_item(tcx, item);
            Some(instance(
                item,
                args.rebase_onto(tcx, impl_def_id, impl_args),
                item,
            ))
        });
        // An impl may leave the item out where the trait gives it, as a default body or derived
        // from the impl, and a derived `PartialOrd` has a `compares` with no impl of its trait.
        let given_by_trait = tcx.defaultness(def_id).has_value()
            || self.is_derived_predicate(def_id)
            || Some(trait_def_id) == self.def_ids().partial_ord_spec();
        in_impls
            .chain(given_by_trait.then(|| instance(def_id, generic_args, caller.owner)))
            .collect()
    }

    /// The impls that `trait_ref`, written in the type parameters of `owner`, may stand for at an
    /// instance of `owner`: those the bounds written on `owner`, which rustc checks at every call of
    /// it, admit. Each comes with its arguments there; one that the bounds leave open is the
    /// impl's own parameter.
    fn impls_reached(
        &self,
        trait_ref: mir_ty::TraitRef<'tcx>,
        owner: DefId,
    ) -> Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let tcx = self.tcx;
        let bounds = tcx.param_env(owner).caller_bounds();
        let args_reached = |impl_def_id: DefId| {
            let infcx = tcx
                .infer_ctxt()
                .build(mir_ty::TypingMode::non_body_analysis());
            let ocx = ObligationCtxt::new(&infcx);
            let (cause, no_env) = (ObligationCause::dummy(), mir_ty::ParamEnv::empty());
            let owner_args = infcx.fresh_args_for_item(DUMMY_SP, owner);
            let impl_args = infcx.fresh_args_for_item(DUMMY_SP, impl_def_id);
            let wanted = mir_ty::EarlyBinder::bind(trait_ref).instantiate(tcx, owner_args);
            let given = tcx.impl_trait_ref(impl_def_id)?.instantiate(tcx, impl_args);
            let given = ocx.normalize(&cause, no_env, given);
            ocx.eq(&cause, no_env, wanted, given).ok()?;
            let bounds = mir_ty::EarlyBinder::bind(bounds).instantiate(tcx, owner_args);
            ocx.register_obligations(
                bounds
                    .iter()
                    .map(|bound| Obligation::new(tcx, cause.clone(), no_env, bound)),
            );
            if !ocx.select_where_possible().is_empty() {
                return None;
            }
            let impl_args = infcx.resolve_vars_if_possible(impl_args);
            let args = mir_ty::GenericArgs::for_item(tcx, impl_def_id, |param, _| {
                let arg = impl_args[param.index as usize];
                if arg.has_non_region_infer() {
                    tcx.mk_param_from_def(param)
                } else {
                    tcx.erase_regions(arg)
                }
            });
            Some((impl_def_id, args))
        };
        tcx.all_impls(trait_ref.def_id)
            .filter_map(args_reached)
            .collect()
    }
}

/// The term of a `ghost!`, given the body of its formula function: `log_eq_args(&value,
/// &term).log_eq()`. That equation defines the value, and is itself no read of the term's `&mut`s.
fn ghost_term<'tcx>(body: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    let ExprKind::MethodCall(_, operands, [], _) = peel_wrappers(body).kind else {
        panic!("the formula of a `ghost!` is an equation");
    };
    let ExprKind::Call(_, [_, term]) = operands.kind else {
        panic!("the formula of a `ghost!` equates two operands");
    };
    let ExprKind::AddrOf(_, _, term) = term.kind else {
        panic!("the formula of a `ghost!` takes its operands by reference");
    };
    term
}

/// The formula of a `choose!`, given the body of its formula function: `witness(formula, value)`.
fn chosen_formula<'tcx>(body: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    let ExprKind::Call(_, [formula, _]) = peel_wrappers(body).kind else {
        panic!("the formula of a `choose!` is given a witness");
    };
    formula
}

/// The walk over the body of one instance, the closures of its quantifiers included.
struct BodySearch<'a, 'tcx> {
    analyzer: &'a analyze::Analyzer<'tcx>,
    instance: &'a SpecFnInstance<'tcx>,
    typeck: &'tcx mir_ty::TypeckResults<'tcx>,
    type_builder: TypeBuilder<'tcx>,
    /// The first expression that reads a final value.
    read: Option<FinalValueRead>,
    /// The predicates and logic functions called.
    called: Vec<SpecFnInstance<'tcx>>,
}

impl<'a, 'tcx> BodySearch<'a, 'tcx> {
    fn new(analyzer: &'a analyze::Analyzer<'tcx>, instance: &'a SpecFnInstance<'tcx>) -> Self {
        Self {
            analyzer,
            instance,
            typeck: analyzer.tcx.typeck(instance.def_id.expect_local()),
            type_builder: analyzer.type_builder(analyzer.def_ids(), instance.owner),
            read: None,
            called: Vec::new(),
        }
    }

    /// `value`, from the type-check results of the body, at the instance's generic arguments.
    fn instantiated<T: mir_ty::TypeFoldable<TyCtxt<'tcx>>>(&self, value: T) -> T {
        mir_ty::EarlyBinder::bind(value).instantiate(self.analyzer.tcx, self.instance.generic_args)
    }

    fn expr_ty(&self, expr: &Expr<'tcx>) -> mir_ty::Ty<'tcx> {
        let typing_env = mir_ty::TypingEnv::post_analysis(self.analyzer.tcx, self.instance.owner);
        analyze::normalize(
            self.analyzer.tcx,
            typing_env,
            self.instantiated(self.typeck.expr_ty(expr)),
        )
    }

    /// How `expr` reads a final value itself, apart from its operands and what it calls.
    fn read_by(&self, expr: &'tcx Expr<'tcx>) -> Option<String> {
        let def_ids = self.analyzer.def_ids();
        let holding_a_borrow = |operands: &'tcx [Expr<'tcx>]| {
            operands
                .iter()
                .map(|operand| self.expr_ty(operand))
                .find(|ty| self.type_builder.may_hold_final_value(*ty))
        };
        match expr.kind {
            ExprKind::Unary(UnOp::Not, operand) => {
                let ty = self.expr_ty(operand);
                self.type_builder
                    .has_final_value(ty)
                    .then(|| "it is read here".to_owned())
            }
            ExprKind::Binary(op, lhs, rhs) if matches!(op.node, BinOpKind::Eq | BinOpKind::Ne) => {
                let ty = holding_a_borrow(std::slice::from_ref(lhs))
                    .or_else(|| holding_a_borrow(std::slice::from_ref(rhs)))?;
                Some(compares_note(ty))
            }
            // An array indexed by a type that holds a `&mut` compares the index with its keys.
            ExprKind::Index(_, index, _) => {
                holding_a_borrow(std::slice::from_ref(index)).map(compares_note)
            }
            ExprKind::Call(func, operands) => {
                let callee = self.callee(func)?;
                if Some(callee) == def_ids.log_eq_args() {
                    return holding_a_borrow(operands).map(compares_note);
                }
                let of_closure = [
                    def_ids.closure_precondition(),
                    def_ids.closure_postcondition(),
                    def_ids.closure_hist_inv(),
                ];
                if !of_closure.contains(&Some(callee)) || self.contract_named(expr).is_some() {
                    return None;
                }
                let ty = holding_a_borrow(operands)?;
                Some(format!(
                    "a contract may read the final value of a `&mut`, which this value of type \
                     `{ty}` may hold"
                ))
            }
            _ => None,
        }
    }

    fn callee(&self, func: &Expr<'tcx>) -> Option<DefId> {
        let ExprKind::Path(qpath) = &func.kind else {
            return None;
        };
        self.typeck.qpath_res(qpath, func.hir_id).opt_def_id()
    }

    /// The function whose contract `expr` names, when it is a `pre!` or `post!` of one.
    fn contract_named(&self, expr: &Expr<'tcx>) -> Option<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let ExprKind::Call(func, [receiver, ..]) = expr.kind else {
            return None;
        };
        let def_ids = self.analyzer.def_ids();
        let of_fn = [
            def_ids.closure_precondition(),
            def_ids.closure_postcondition(),
        ];
        match *self.expr_ty(receiver).kind() {
            mir_ty::TyKind::FnDef(def_id, args) if of_fn.contains(&self.callee(func)) => {
                Some((def_id, args))
            }
            _ => None,
        }
    }

    /// The predicate or logic function `expr` calls.
    fn spec_fn_called(&self, expr: &Expr<'tcx>) -> Option<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let ExprKind::Call(func, _) = expr.kind else {
            return None;
        };
        let callee = self.callee(func)?;
        let spec_fn_paths = [
            analyze::annot::predicate_path(),
            analyze::annot::logic_path(),
        ];
        spec_fn_paths
            .iter()
            .any(|path| analyze::annot::has_thrust_attr(self.analyzer.tcx, callee, path))
            .then(|| {
                let generic_args = self.instantiated(self.typeck.node_args(func.hir_id));
                (callee, generic_args)
            })
    }

    fn called_by(&self, expr: &Expr<'tcx>) -> Vec<SpecFnInstance<'tcx>> {
        let called = self
            .spec_fn_called(expr)
            .or_else(|| self.contract_named(expr));
        called.map_or(Vec::new(), |(def_id, generic_args)| {
            self.analyzer
                .called_spec_fns(self.instance, def_id, generic_args, expr.span)
        })
    }
}

fn compares_note(ty: mir_ty::Ty<'_>) -> String {
    format!(
        "this compares values of type `{ty}`, which may hold a `&mut`: two are equal only if \
         their final values are"
    )
}

impl<'tcx> Visitor<'tcx> for BodySearch<'_, 'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.analyzer.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if self.read.is_none() {
            self.read = self.read_by(expr).map(|how| FinalValueRead {
                span: expr.span,
                how,
            });
        }
        self.called.extend(self.called_by(expr));
        intravisit::walk_expr(self, expr);
    }
}
