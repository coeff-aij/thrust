//! Keeps a ghost value from deciding the final value of a `&mut` by that final value itself.
//!
//! The program can store a ghost value through a borrow, whose final value is then made of it.
//! Three rules keep that final value from being made of itself, which nothing satisfies, so that
//! everything after the store would hold:
//!
//! - The term of a `ghost!`, and the formula of a `choose!`, read no final value
//!   ([`analyze::Analyzer::reject_final_value_read`]): `*r = ghost!(!r + 1)` would make `!r` one
//!   more than `!r`. A term may keep a whole `&mut`, whose final value it then does not read.
//! - They name no variable that is mutably borrowed ([`borrowed_variable`]): its value in the
//!   logic is the final value of the borrow.
//! - They keep no value whose type holds itself through a `&mut` ([`own_borrow`]): `!r` would be a
//!   value with `!r` inside. With any other type, the final values that a ghost keeps are of
//!   places that cannot hold a ghost of that type again, at any depth.
//!
//! Creusot allows neither `^` nor a `#[logic(prophetic)]` function in `snapshot!`, and Verus no
//! prophetic value in `Ghost(..)`. Unlike theirs, a predicate or logic function that reads a final
//! value is not declared so: its body is read here, at the type arguments of the call. A trait's
//! item at a type parameter stands for the items of all the impls that the parameter's bounds
//! leave possible in the crate, as in [`super::derived_pred`].

pub mod borrowed_variable;
mod own_borrow;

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
}

/// An expression that reads a final value, or may read one, and how.
struct FinalValueRead {
    span: Span,
    how: String,
}

impl<'tcx> analyze::Analyzer<'tcx> {
    /// The term of a `ghost!`, or the formula of a `choose!`, as written, given its formula function.
    pub fn written_ghost_term(&self, formula_fn: LocalDefId) -> &'tcx Expr<'tcx> {
        written_term(self.tcx.hir_body_owned_by(formula_fn).value)
    }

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
        let term = self.written_ghost_term(formula_fn);
        let Some(read) = self.final_value_read(SpecFnInstance {
            def_id: formula_fn.to_def_id(),
            generic_args,
            owner,
            body: Some(term),
        }) else {
            return;
        };
        let what = match marker {
            FormulaMarker::Ghost => "ghost!",
            FormulaMarker::Choose => "choose!",
            FormulaMarker::Assert | FormulaMarker::Assume => {
                unreachable!("a statement gives the program no value")
            }
        };
        let (or_result, or_given, join, or_handle) = if self.def_ids().has_thread_specs() {
            (
                ", or the result of a thread before it is joined",
                " or given to that thread",
                "; a thread's result is what `join` returns",
                " and `!handle`",
            )
        } else {
            Default::default()
        };
        self.tcx
            .dcx()
            .struct_span_fatal(
                term.span,
                format!(
                    "this `{what}` reads the final value of a `&mut`{or_result}, which would be \
                     defined by itself if the ghost value were stored through that borrow{or_given}"
                ),
            )
            .with_span_note(read.span, read.how)
            .with_help(format!(
                "after the last use of a borrow `r`, the final value is `*r`, and the value of \
                 the variable it borrows{join}; contracts, invariants and `proof_assert!` may \
                 read `!r`{or_handle}"
            ))
            .emit()
    }

    /// The first final value found read by `root` or by what it calls.
    fn final_value_read(&self, root: SpecFnInstance<'tcx>) -> Option<FinalValueRead> {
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
            if read.is_some() {
                return read;
            }
        }
        None
    }

    fn depends_on_all_of(&self, ty: mir_ty::Ty<'tcx>) -> String {
        let or_param = if ty.has_param() {
            "; no bound says that a type parameter holds none, but a trait's logic function can \
             give what is needed of the value"
        } else {
            ""
        };
        let or_handle = if self.def_ids().has_thread_specs() {
            ", or the handle of a thread"
        } else {
            ""
        };
        format!(
            "this depends on all of a value of type `{ty}`, which may hold a `&mut`, its final \
             value included{or_handle}{or_param}"
        )
    }

    /// What `instance` says may depend on the final value of any `&mut` in its signature.
    fn read_by_unknown_body(&self, instance: &SpecFnInstance<'tcx>) -> Option<FinalValueRead> {
        let type_builder = self.type_builder(self.def_ids(), instance.owner);
        let mut tys = self.signature_tys(instance).iter();
        let ty = tys.find(|ty| type_builder.may_hold_final_value(*ty))?;
        Some(FinalValueRead {
            span: self.tcx.def_span(instance.def_id),
            how: self.depends_on_all_of(ty),
        })
    }

    /// The definitions that a call of `def_id` at `generic_args`, at `span` in the body of `caller`,
    /// may stand for: the one it resolves to, or, at a type parameter, the item's in the trait and
    /// in every impl.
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
        };
        let typing_env =
            analyze::predicate_typing_env(tcx, caller.owner, self.def_ids().model_ty());
        let resolved = analyze::resolved_callee(tcx, typing_env, def_id, generic_args);
        if let Some(resolved) = resolved {
            return vec![instance(resolved.def_id(), resolved.args, caller.owner)];
        }
        let trait_def_id = tcx
            .trait_of_assoc(def_id)
            .expect("only a trait's item stands for several definitions");
        let trait_ref = mir_ty::TraitRef::from_assoc(tcx, trait_def_id, generic_args);
        let reached = self.impls_reached(trait_ref, caller.owner);
        let from_trait = instance(def_id, generic_args, caller.owner);
        // Where the bounds admit none of the trait's impls, nothing is known of the item but its
        // signature. Where the trait has no impl at all, the crate cannot call the item, and only
        // a `&mut` that the signature itself names counts.
        let type_builder = self.type_builder(self.def_ids(), caller.owner);
        let is_unknown = reached.is_empty()
            && (tcx.all_impls(trait_def_id).next().is_some()
                || self
                    .signature_tys(&from_trait)
                    .iter()
                    .any(|ty| type_builder.shows_final_value(ty)));
        let in_impls = reached.into_iter().filter_map(|(impl_def_id, impl_args)| {
            let item = *tcx.impl_item_implementor_ids(impl_def_id).get(&def_id)?;
            // An operation on models, such as `Ghost`'s `deref`, has no contract to name.
            if analyze::annot::has_thrust_attr(tcx, item, &analyze::annot::model_operation_path()) {
                return None;
            }
            let args = mir_ty::GenericArgs::identity_for_item(tcx, item);
            let item = instance(item, args.rebase_onto(tcx, impl_def_id, impl_args), item);
            self.reject_own_borrow_in_signature(&item, span);
            Some(item)
        });
        // An impl may leave the item out where the trait gives it, as a default body or derived
        // from the impl, and a derived `PartialOrd` has a `compares` with no impl of its trait.
        let given_by_trait = tcx.defaultness(def_id).has_value()
            || self.is_derived_predicate(def_id)
            || Some(trait_def_id) == self.def_ids().partial_ord_spec();
        let from_trait = (given_by_trait || is_unknown).then_some(SpecFnInstance {
            body: from_trait.body.filter(|_| given_by_trait),
            ..from_trait
        });
        in_impls.chain(from_trait).collect()
    }

    /// The types of the arguments and of the result of `instance`.
    fn signature_tys(
        &self,
        instance: &SpecFnInstance<'tcx>,
    ) -> &'tcx mir_ty::List<mir_ty::Ty<'tcx>> {
        let sig = self
            .tcx
            .fn_sig(instance.def_id)
            .instantiate(self.tcx, instance.generic_args);
        self.tcx
            .instantiate_bound_regions_with_erased(sig)
            .inputs_and_output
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
            let wanted = ocx.normalize(&cause, no_env, wanted);
            let given = tcx.impl_trait_ref(impl_def_id)?.instantiate(tcx, impl_args);
            let given = ocx.normalize(&cause, no_env, given);
            // Two types differ for good only if neither names an associated type still unknown.
            let differ = ocx.eq(&cause, no_env, wanted, given).is_err();
            if differ && !wanted.has_aliases() && !given.has_aliases() {
                return None;
            }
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

/// What a `ghost!` or a `choose!` is written with, given the body of its formula function:
/// `log_eq_args(&value, &term).log_eq()` or `witness(formula, value)`. The equation defines the
/// value, and is itself no read of the `&mut`s in the term.
fn written_term<'tcx>(body: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    let equated = match peel_wrappers(body).kind {
        ExprKind::Call(_, [formula, _]) => return formula,
        ExprKind::MethodCall(_, operands, [], _) => operands.kind,
        _ => panic!("the formula of a `ghost!` or a `choose!` relates its value to a term"),
    };
    let ExprKind::Call(_, [_, term]) = equated else {
        panic!("the formula of a `ghost!` equates two operands");
    };
    let ExprKind::AddrOf(_, _, term) = term.kind else {
        panic!("the formula of a `ghost!` takes its operands by reference");
    };
    term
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
        let read_whole: Vec<_> = match expr.kind {
            ExprKind::Unary(UnOp::Not, operand) => {
                let is_final = self.type_builder.has_final_value(self.expr_ty(operand));
                return is_final.then(|| "it is read here".to_owned());
            }
            ExprKind::Binary(op, lhs, rhs) if matches!(op.node, BinOpKind::Eq | BinOpKind::Ne) => {
                vec![lhs, rhs]
            }
            // An array indexed by a type that holds a `&mut` compares the index with its keys.
            ExprKind::Index(_, index, _) => vec![index],
            ExprKind::Call(func, operands) => {
                let reads_operands = [
                    def_ids.log_eq_args(),
                    def_ids.closure_precondition(),
                    def_ids.closure_postcondition(),
                    def_ids.closure_hist_inv(),
                    def_ids.lock_invariant(),
                ];
                let callee = self.callee(func)?;
                if !reads_operands.contains(&Some(callee)) || self.followed(expr).is_some() {
                    return None;
                }
                operands.iter().collect()
            }
            _ => return None,
        };
        read_whole
            .into_iter()
            .map(|operand| self.expr_ty(operand))
            .find(|ty| self.type_builder.may_hold_final_value(*ty))
            .map(|ty| self.analyzer.depends_on_all_of(ty))
    }

    fn callee(&self, func: &Expr<'tcx>) -> Option<DefId> {
        let ExprKind::Path(qpath) = &func.kind else {
            return None;
        };
        self.typeck.qpath_res(qpath, func.hir_id).opt_def_id()
    }

    /// The function whose body or signature decides what `expr` reads besides its operands: the
    /// predicate or logic function it calls, or the function whose `pre!` or `post!` it is.
    fn followed(&self, expr: &Expr<'tcx>) -> Option<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let ExprKind::Call(func, operands) = expr.kind else {
            return None;
        };
        let callee = self.callee(func)?;
        let (tcx, def_ids) = (self.analyzer.tcx, self.analyzer.def_ids());
        let spec_fn_paths = [
            analyze::annot::predicate_path(),
            analyze::annot::logic_path(),
        ];
        if spec_fn_paths
            .iter()
            .any(|path| analyze::annot::has_thrust_attr(tcx, callee, path))
        {
            let generic_args = self.instantiated(self.typeck.node_args(func.hir_id));
            return Some((callee, generic_args));
        }
        let of_fn = [
            def_ids.closure_precondition(),
            def_ids.closure_postcondition(),
        ];
        match *self.expr_ty(operands.first()?).kind() {
            mir_ty::TyKind::FnDef(def_id, args) if of_fn.contains(&Some(callee)) => {
                Some((def_id, args))
            }
            _ => None,
        }
    }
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
        if let Some((def_id, generic_args)) = self.followed(expr) {
            let called =
                self.analyzer
                    .called_spec_fns(self.instance, def_id, generic_args, expr.span);
            self.called.extend(called);
        }
        intravisit::walk_expr(self, expr);
    }
}
