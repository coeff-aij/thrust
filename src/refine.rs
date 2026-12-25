//! Core logic of refinement typing.
//!
//! This module includes the definition of the refinement typing environment and the template
//! type generation from MIR types.
//!
//! This module is used by the [`crate::analyze`] module. There is currently no clear boundary between
//! the `analyze` and `refine` modules, so it is a TODO to integrate this into the `analyze`
//! module and remove this one.

mod template;
pub use template::{array_model_type, InnerArrays, TemplateRegistry, TemplateScope, TypeBuilder};

mod basic_block;
pub use basic_block::{BasicBlockType, BasicBlockTypeParamKind};

mod env;
pub use env::{
    Assumption, EntryValue, EnumDefProvider, EnumPlacesToExpand, Env, ExistentialNames, PathStep,
    PlaceType, PlaceTypeBuilder, PlaceTypeVar, ProjStep, TempVarIdx, Var, VarPath,
};

use crate::chc::{DatatypeSymbol, ForallPred, Sort, UserDefinedPred};
use rustc_middle::ty as mir_ty;
use rustc_span::def_id::DefId;

pub fn stable_def_id_symbol(tcx: mir_ty::TyCtxt<'_>, did: DefId, prefix: &str) -> String {
    let hash = tcx.def_path_hash(did);
    let path = tcx.def_path(did);
    if let Some(name) = path.data.last().and_then(|d| d.data.get_opt_name()) {
        tracing::debug!("stable_def_id_symbol: name={}", name);
        let name = name
            .as_str()
            .replace(|c: char| !c.is_alphanumeric() && c != '_', "_");
        format!("{}_{}_{}", prefix, name, hash.0.to_hex())
    } else {
        hash.0.to_hex()
    }
}

/// `ty` with `X` for each model `<X as Model>::Ty` where `X` names a type parameter, `model` being
/// that associated type.
pub fn models_as_types<'tcx>(
    tcx: mir_ty::TyCtxt<'tcx>,
    model: DefId,
    ty: mir_ty::Ty<'tcx>,
) -> mir_ty::Ty<'tcx> {
    use mir_ty::{TypeFoldable as _, TypeVisitableExt as _};
    ty.fold_with(&mut mir_ty::BottomUpFolder {
        tcx,
        ty_op: |ty| match ty.kind() {
            mir_ty::TyKind::Alias(mir_ty::AliasTyKind::Projection, alias)
                if alias.def_id == model && alias.self_ty().has_non_region_param() =>
            {
                alias.self_ty()
            }
            _ => ty,
        },
        lt_op: |lt| lt,
        ct_op: |ct| ct,
    })
}

pub fn datatype_symbol(tcx: mir_ty::TyCtxt<'_>, did: DefId) -> DatatypeSymbol {
    DatatypeSymbol::new(stable_def_id_symbol(tcx, did, "d")).named(tcx.def_path_str(did))
}

/// The symbol of the constructor of `variant` of the datatype `d_sym`.
pub fn variant_symbol(d_sym: &DatatypeSymbol, variant: impl std::fmt::Display) -> DatatypeSymbol {
    d_sym.member(variant)
}

pub fn user_defined_pred(tcx: mir_ty::TyCtxt<'_>, did: DefId) -> UserDefinedPred {
    UserDefinedPred::new(stable_def_id_symbol(tcx, did, "p")).named(tcx.def_path_str(did))
}

/// The symbol for the copy of `did`'s predicate emitted at the instantiation
/// `instance` of the declaring item's type parameters.
pub fn user_defined_pred_at_instance(
    tcx: mir_ty::TyCtxt<'_>,
    did: DefId,
    instance: Vec<Sort>,
) -> UserDefinedPred {
    UserDefinedPred::at_instance(stable_def_id_symbol(tcx, did, "p"), instance)
        .named(tcx.def_path_str(did))
}

/// The symbol of `did`, a trait item read at a type parameter or a closure type parameter, in the
/// function `owner_fn_id`, its closures included. Each function has its own symbol: its sorts, and
/// what laws say of it, are read under the function's own `where` clauses, which need not hold in
/// another function of the same impl. Creusot translates each function into a module of its own,
/// with the same effect.
fn symbol_in_function(
    tcx: mir_ty::TyCtxt<'_>,
    did: DefId,
    prefix: &str,
    owner_fn_id: DefId,
) -> String {
    let function = tcx.typeck_root_def_id(owner_fn_id);
    format!(
        "{}_{}",
        stable_def_id_symbol(tcx, did, prefix),
        stable_def_id_symbol(tcx, function, "in")
    )
}

/// The predicate of the trait item `did`: with the `prefix` `q`, the one a predicate stands for;
/// with `q_method_post`, the postcondition of a method that has no specification, which its calls
/// and the `post!` in the contracts that name it share.
pub fn trait_forall_pred(
    tcx: mir_ty::TyCtxt<'_>,
    did: DefId,
    prefix: &str,
    owner_fn_id: DefId,
    type_arguments: String,
    type_parameters: Vec<Sort>,
    params: Vec<Sort>,
) -> ForallPred {
    ForallPred::new(
        symbol_in_function(tcx, did, prefix, owner_fn_id),
        type_arguments,
        type_parameters,
        params,
    )
}

pub fn trait_forall_fn(
    tcx: mir_ty::TyCtxt<'_>,
    did: DefId,
    owner_fn_id: DefId,
    type_arguments: String,
    type_parameters: Vec<Sort>,
    params: Vec<Sort>,
    result: Sort,
) -> ForallPred {
    ForallPred::function(
        symbol_in_function(tcx, did, "q", owner_fn_id),
        type_arguments,
        type_parameters,
        params,
        result,
    )
}

pub fn closure_pre_forall_pred(
    tcx: mir_ty::TyCtxt<'_>,
    did: DefId,
    owner_fn_id: DefId,
    type_arguments: String,
    type_parameters: Vec<Sort>,
    params: Vec<Sort>,
) -> ForallPred {
    ForallPred::new(
        symbol_in_function(tcx, did, "q_pre", owner_fn_id),
        type_arguments,
        type_parameters,
        params,
    )
}

pub fn closure_post_forall_pred(
    tcx: mir_ty::TyCtxt<'_>,
    did: DefId,
    owner_fn_id: DefId,
    type_arguments: String,
    type_parameters: Vec<Sort>,
    params: Vec<Sort>,
) -> ForallPred {
    ForallPred::new(
        symbol_in_function(tcx, did, "q_post", owner_fn_id),
        type_arguments,
        type_parameters,
        params,
    )
}

/// Creusot's `resolve` of a value of the closure type parameter `did`, see
/// [`TypeBuilder::closure_resolve_pred`].
pub fn closure_resolve_forall_pred(
    tcx: mir_ty::TyCtxt<'_>,
    did: DefId,
    type_arguments: String,
    type_parameters: Vec<Sort>,
    params: Vec<Sort>,
) -> ForallPred {
    ForallPred::new(
        stable_def_id_symbol(tcx, did, "q_resolve"),
        type_arguments,
        type_parameters,
        params,
    )
}

pub fn closure_hist_inv_forall_pred(
    tcx: mir_ty::TyCtxt<'_>,
    did: DefId,
    owner_fn_id: DefId,
    type_arguments: String,
    type_parameters: Vec<Sort>,
    params: Vec<Sort>,
) -> ForallPred {
    ForallPred::new(
        symbol_in_function(tcx, did, "q_hist_inv", owner_fn_id),
        type_arguments,
        type_parameters,
        params,
    )
}
