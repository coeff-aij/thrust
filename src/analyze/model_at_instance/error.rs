//! The error for a call at which the callee would have to be checked again with the models of the
//! instance and cannot be: its type arguments name the caller's own type parameters, or the call is
//! in the body that is being checked.

use std::collections::HashSet;

use rustc_middle::mir;
use rustc_middle::ty as mir_ty;
use rustc_span::def_id::DefId;
use rustc_span::Span;

use super::FnAt;
use crate::analyze::{self, derive, Analyzer};
use crate::refine::TypeBuilder;

/// The innermost type in `ty` without a `Model` for `type_builder`, `ty` itself included, whose own
/// parts have one.
fn part_without_model<'tcx>(
    type_builder: &TypeBuilder<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> Option<mir_ty::Ty<'tcx>> {
    if type_builder.has_model(ty) {
        return None;
    }
    let mut parts = ty.walk().skip(1).filter_map(|part| part.as_type());
    let part = parts.find_map(|part| part_without_model(type_builder, part));
    Some(part.unwrap_or(ty))
}

/// Whether each type parameter that `ty` names is another type parameter at `args`, so that `ty`
/// has another model there only by the bounds on it.
fn names_distinct_params<'tcx>(ty: mir_ty::Ty<'tcx>, args: mir_ty::GenericArgsRef<'tcx>) -> bool {
    let param = |arg: mir_ty::GenericArg<'tcx>| match arg.as_type()?.kind() {
        mir_ty::TyKind::Param(param) => Some(param.index),
        _ => None,
    };
    let named: HashSet<u32> = ty.walk().filter_map(param).collect();
    let at_args: HashSet<Option<u32>> = named.iter().map(|i| param(args[*i as usize])).collect();
    at_args.len() == named.len() && !at_args.contains(&None)
}

impl<'tcx> Analyzer<'tcx> {
    /// Stops at the call of `def_id` at `generic_args` in `caller_def_id`, where a type of `def_id`
    /// has another model ([`Self::has_other_model_at_instance`]).
    pub(in crate::analyze) fn stop_at_other_model(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> ! {
        let other = self.other_model_at_instance(def_id, generic_args, caller_def_id);
        let other = other.expect("a call at another model");
        let tcx = self.tcx;
        let used_at = self.type_builder(self.def_ids(), caller_def_id);
        let checked = self.modeled_ty(other.ty);
        let used = used_at.instantiate(checked, generic_args);
        let (caller, callee) = (tcx.def_path_str(caller_def_id), tcx.def_path_str(def_id));
        let of = if other.is_in_formula {
            "which a contract names"
        } else {
            "the type of a value"
        };
        let place = if def_id == caller_def_id {
            "inside its own analysis"
        } else {
            "over the type parameters of its caller"
        };
        let mut error = tcx.dcx().struct_span_fatal(
            self.call_span((def_id, generic_args), caller_def_id),
            format!(
                "`{caller}` calls `{}`, where `{used}`, {of}, has another `Model` than `{checked}` has \
                 over the type parameters of `{callee}`; its body cannot be checked at that model \
                 {place}, which is not supported",
                tcx.def_path_str_with_args(def_id, generic_args),
            ),
        );
        let part = part_without_model(&used_at, used).filter(|part| *part != used);
        if let Some(part) = part {
            error.note(format!(
                "`{part}` has no `Model`, and so `{used}` has none and is taken as its fields"
            ));
        }
        let gives_same_model =
            |part: &mir_ty::Ty<'tcx>| part.is_adt() && !self.has_impl_of_model_naming(used, *part);
        let is_own_call = def_id == caller_def_id;
        let is_derived = derive::derived_trait(tcx, def_id).is_some();
        if let Some(part) = part.filter(gives_same_model) {
            error.help(format!(
                "with a `Model` for `{part}`, `{used}` has the model that `{callee}` is checked with"
            ));
        } else if is_own_call || is_derived {
            // A bound would have to hold of the function's own type parameters, too, and its copy
            // would call another one. The impl of a derived method takes neither.
        } else if part.is_none() && names_distinct_params(checked, generic_args) {
            error.help(format!(
                "written on `{callee}`, too, the bound of `{caller}` that gives `{used}` this model \
                 has the body checked at it over the type parameters of `{callee}`"
            ));
        } else {
            error.help(format!(
                "a copy of `{callee}` written for `{used}` in place of `{checked}` has its body \
                 checked at that model"
            ));
        }
        error.emit()
    }

    /// Whether an impl of `Model` that may be for `ty` or a part of it is written for a type that
    /// names `part`, as `impl Model for W<Part>` is: the impl for `W<T>` under `T: Model` would
    /// overlap it if `part` had a `Model`.
    fn has_impl_of_model_naming(&self, ty: mir_ty::Ty<'tcx>, part: mir_ty::Ty<'tcx>) -> bool {
        let tcx = self.tcx;
        let Some(model_trait) = self.model_trait() else {
            return false;
        };
        let mut is_found = false;
        for ty in ty.walk().filter_map(|part| part.as_type()) {
            tcx.for_each_relevant_impl(model_trait, ty, |impl_def_id| {
                let header = tcx.type_of(impl_def_id).instantiate_identity();
                is_found |= header.walk().skip(1).any(|arg| arg.as_type() == Some(part));
            });
        }
        is_found
    }

    /// `ty`, or the type whose model it is: `X` for `<X as Model>::Ty`.
    fn modeled_ty(&self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
        match ty.kind() {
            mir_ty::TyKind::Alias(_, alias) if Some(alias.def_id) == self.def_ids().model_ty() => {
                self.modeled_ty(alias.args.type_at(0))
            }
            _ => ty,
        }
    }

    /// Where the body of `caller_def_id` calls `callee`, or the caller itself when the call is in
    /// code analyzed as a part of it.
    fn call_span(&self, (def_id, args): FnAt<'tcx>, caller_def_id: DefId) -> Span {
        let tcx = self.tcx;
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, caller_def_id);
        let callee = (def_id, tcx.erase_regions(args));
        let body = tcx.optimized_mir(caller_def_id);
        let is_callee = |block: &&mir::BasicBlockData<'tcx>| {
            let mir::TerminatorKind::Call { func, .. } = &block.terminator().kind else {
                return false;
            };
            let func = analyze::normalize(tcx, typing_env, func.ty(body, tcx));
            let mir_ty::TyKind::FnDef(def_id, args) = *func.kind() else {
                return false;
            };
            let resolved = analyze::resolved_callee(tcx, typing_env, def_id, args);
            (def_id, args) == callee
                || resolved.is_some_and(|called| (called.def_id(), called.args) == callee)
        };
        let call = body.basic_blocks.iter().find(is_callee);
        call.map_or(tcx.def_span(caller_def_id), |block| {
            block.terminator().source_info.span
        })
    }
}
