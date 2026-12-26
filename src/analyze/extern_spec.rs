//! Extern specs at calls: which calls a spec covers and at which arguments, and the checks, at
//! each instance of a generic def, of what its analysis assumed at its type parameters (spec
//! bounds, bound impls and total methods).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use rustc_index::IndexVec;
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze::basic_block::trait_object::makes_trait_object;
use crate::analyze::fn_mut_reuse::fn_mut_bounded_params;
use crate::analyze::model_eq::{is_model_eq_clause, model_eq_bound, SpecBound};
use crate::analyze::{self, annot, derive, Analyzer, DefTy, DeferredDefTy};
use crate::chc;
use crate::pretty::PrettyDisplayExt as _;
use crate::rty;

/// What generic analyses assumed at their type parameters, checked at each instance once every
/// body is analysed.
#[derive(Clone, Default)]
pub(super) struct SpecAssumptions<'tcx> {
    /// The `ModelEq` bounds a body assumed at a type parameter or an unresolved projection, keyed
    /// by the typeck root of the def it was analysed under; see [`classify_spec_bounds`].
    assumed_spec_bounds: RefCell<HashMap<DefId, Vec<mir_ty::Clause<'tcx>>>>,
    /// The spec bounds reported as not stated, by the item that would state them; see
    /// [`Analyzer::report_unstated_spec_bound`].
    unstated_spec_bounds: RefCell<HashSet<(DefId, mir_ty::Clause<'tcx>)>>,
    /// The trait spec premises of each crate impl method, by its typeck root; see
    /// [`Analyzer::trait_spec_premises`].
    trait_spec_premises: RefCell<HashMap<DefId, Vec<mir_ty::Clause<'tcx>>>>,
    /// The trait methods without a specification a body called, or a contract named by `pre!`, at
    /// its type parameters, keyed like `assumed_spec_bounds`; see
    /// [`Analyzer::check_reused_total_methods`].
    assumed_total_methods: RefCell<HashMap<DefId, Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)>>>,
    /// The contracts of trait methods and std functions read where nothing else checks the code
    /// that runs, keyed like `assumed_spec_bounds`; see [`Analyzer::check_contract_reads`].
    contract_reads: RefCell<HashMap<DefId, Vec<ContractRead<'tcx>>>>,
    /// The trait bounds of std impls a body called at its type parameters, keyed like
    /// `assumed_spec_bounds`; see [`Analyzer::check_reused_bound_impls`].
    assumed_bound_impls: RefCell<HashMap<DefId, Vec<mir_ty::TraitRef<'tcx>>>>,
    /// The unsize coercions of a body that may make a trait object at its type parameters, keyed
    /// like `assumed_spec_bounds`; see [`Analyzer::check_reused_unsizes`].
    open_unsizes: RefCell<HashMap<DefId, Vec<Unsize<'tcx>>>>,
    /// The generic defs a body used the contract of as instantiated at its type parameters, keyed
    /// like `assumed_spec_bounds`; see [`Analyzer::expand_reused_calls`].
    reused_calls: RefCell<HashMap<DefId, Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)>>>,
}

/// The contract of `method`, a trait method or a std function, at `args`, read by `reader`. What
/// runs there must meet it ([`Analyzer::check_contract_read`]).
///
/// These places hand out a contract that is not the one of the code that runs, and each records
/// the read:
/// - a call, and a function item made a function pointer (`basic_block::Analyzer::callable_ty`);
/// - `pre!` and `post!`, also those of a function item given as a closure
///   (`annot_fn::AnnotFnTranslator::fn_def_contract`);
/// - a trait object, made of a value or of another trait object
///   (`basic_block::Analyzer::unsize_to_dyn`);
/// - a std function whose specification rests on an impl of the crate
///   ([`Analyzer::reuse_impl_methods`], [`Analyzer::record_method_std_runs`]).
///
/// A function pointer or a trait object is made by a cast, and every kind of cast is listed in
/// `basic_block::Analyzer::cast_type`. One that a constant holds is refused, but for an associated
/// constant of a type parameter, which is taken as unknown. One that a trusted body makes is its
/// author's to state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ContractRead<'tcx> {
    method: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
    reader: ContractReader<'tcx>,
}

/// An unsize coercion: the type of its operand and its target type.
type Unsize<'tcx> = (mir_ty::Ty<'tcx>, mir_ty::Ty<'tcx>);

/// Who reads a contract, which says where one was handed out.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ContractReader<'tcx> {
    /// A call or a formula, which was given the contract that covers `args`.
    Code,
    /// A call through a trait object of this type, whose vtable holds the method at `args`: it is
    /// given the contract that covers the method at the object's type.
    TraitObject(mir_ty::Ty<'tcx>),
    /// A std function that rests on the method: its specification relies on the contract that
    /// covers `args`, if any.
    Std,
}

impl<'tcx> ContractRead<'tcx> {
    /// The read, made in a generic def, at the def's `args`.
    fn instantiate(self, tcx: TyCtxt<'tcx>, args: mir_ty::GenericArgsRef<'tcx>) -> Self {
        let (method, method_args) = instantiate_method_call(tcx, (self.method, self.args), args);
        let reader = match self.reader {
            ContractReader::TraitObject(ty) => {
                ContractReader::TraitObject(mir_ty::EarlyBinder::bind(ty).instantiate(tcx, args))
            }
            reader => reader,
        };
        ContractRead {
            method,
            args: method_args,
            reader,
        }
    }

    /// The types it is made at.
    fn type_args(&self) -> Vec<mir_ty::GenericArg<'tcx>> {
        let object = match self.reader {
            ContractReader::TraitObject(ty) => Some(ty.into()),
            _ => None,
        };
        self.args.iter().chain(object).collect()
    }

    fn has_param(&self) -> bool {
        use mir_ty::TypeVisitableExt as _;

        self.type_args().iter().any(|arg| arg.has_param())
    }
}

/// Binds the parameters of an extern spec function to the arguments of an actual call, by
/// unifying `target_args` (the spec's own tail call, in the target's parameter space) with
/// `generic_args` (the actual call's instantiation of the same target), lifetimes left out.
///
/// A parameter of the spec occurring in `target_args` is one the spec generalizes over and takes
/// whatever makes the tail call the actual call; any such binding will do, since the spec's
/// contract holds at every value of its parameters. So a projection of a parameter unifies with a
/// projection of the same item by its arguments (`<T as Tr>::A` with `<X as Tr>::A` binds `T` to
/// `X`), unnormalized: a projection never unifies with the type it may normalize to, and the call
/// is then not covered, as before. Anything else the spec fixed is covered only by the same type:
/// the spec's body was checked once, against that one instantiation, and only handles it. Returns
/// `None` when the call is not covered.
pub(super) fn bind_spec_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    spec_def_id: LocalDefId,
    target_args: mir_ty::GenericArgsRef<'tcx>,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
) -> Option<mir_ty::GenericArgsRef<'tcx>> {
    bind_args(tcx, spec_def_id, target_args, generic_args, false)
}

/// [`bind_spec_args`] for a spec of a target that may take ghost const arguments: a const
/// argument the spec's tail call repeats or fixes is a premise of the contract there
/// (`GhostTie`), not a condition on the instance, so a const that does not match is left out of
/// the binding.
pub(super) fn bind_spec_args_of_target<'tcx>(
    tcx: TyCtxt<'tcx>,
    spec_def_id: LocalDefId,
    target_args: mir_ty::GenericArgsRef<'tcx>,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    target_takes_ghost_consts: bool,
) -> Option<mir_ty::GenericArgsRef<'tcx>> {
    bind_args(
        tcx,
        spec_def_id,
        target_args,
        generic_args,
        target_takes_ghost_consts,
    )
}

fn bind_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    spec_def_id: LocalDefId,
    target_args: mir_ty::GenericArgsRef<'tcx>,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    consts_are_premises: bool,
) -> Option<mir_ty::GenericArgsRef<'tcx>> {
    use mir_ty::TypeFoldable as _;
    use mir_ty::TypeVisitableExt as _;
    use rustc_infer::infer::TyCtxtInferExt as _;

    // Rust's own unification binds the spec's parameters; no trait is solved, since the spec's
    // bounds are checked elsewhere.
    let infcx = tcx
        .infer_ctxt()
        .build(mir_ty::TypingMode::non_body_analysis());
    let fresh = infcx.fresh_args_for_item(rustc_span::DUMMY_SP, spec_def_id.to_def_id());
    let target_args = mir_ty::EarlyBinder::bind(target_args).instantiate(tcx, fresh);
    let cause = rustc_infer::traits::ObligationCause::dummy();
    let at = infcx.at(&cause, mir_ty::ParamEnv::empty());
    for (spec_arg, actual_arg) in target_args.iter().zip(generic_args.iter()) {
        if spec_arg.as_region().is_some() {
            continue;
        }
        let (spec_arg, actual_arg) = (tcx.erase_regions(spec_arg), tcx.erase_regions(actual_arg));
        let unified = infcx.commit_if_ok(|_| {
            at.eq(
                rustc_infer::infer::DefineOpaqueTypes::No,
                spec_arg,
                actual_arg,
            )
        });
        let is_const_premise = consts_are_premises && spec_arg.as_const().is_some();
        if unified.is_err() && !is_const_premise {
            return None;
        }
    }
    let fresh =
        fresh.fold_with(&mut rustc_infer::infer::resolve::OpportunisticVarResolver::new(&infcx));
    let bound = mir_ty::GenericArgs::for_item(tcx, spec_def_id.to_def_id(), |param, _| {
        match (&param.kind, fresh[param.index as usize].kind()) {
            (mir_ty::GenericParamDefKind::Lifetime, _) => tcx.lifetimes.re_erased.into(),
            (_, mir_ty::GenericArgKind::Type(ty)) if ty.is_ty_var() => tcx.mk_param_from_def(param),
            (_, mir_ty::GenericArgKind::Const(ct)) if ct.is_ct_infer() => {
                tcx.mk_param_from_def(param)
            }
            (_, _) => tcx.erase_regions(fresh[param.index as usize]),
        }
    });
    // A spec parameter is left unbound only as a whole (absent from the tail call, or a const
    // premise rolled back); the obligations of `eq` are dropped, so none may leave a variable.
    debug_assert!(!bound.has_infer(), "inference variable left in {bound:?}");
    Some(bound)
}

/// Whether some instance of a target is covered by both extern specs: the arguments their own
/// calls give the target unify, with the specs' type parameters and projections free and their
/// bounds disregarded, as Rust's coherence check finds two impls overlapping.
pub(super) fn specs_overlap<'tcx>(
    tcx: TyCtxt<'tcx>,
    spec: &DeferredDefTy<'tcx>,
    other: &DeferredDefTy<'tcx>,
) -> bool {
    use rustc_infer::infer::TyCtxtInferExt as _;

    // A def registered under its own id covers every instance.
    let (Some(spec_args), Some(other_args)) = (spec.target_args, other.target_args) else {
        return true;
    };
    let infcx = tcx.infer_ctxt().build(mir_ty::TypingMode::Coherence);
    let fresh = |local_def_id: LocalDefId, args: mir_ty::GenericArgsRef<'tcx>| {
        let fresh = infcx.fresh_args_for_item(rustc_span::DUMMY_SP, local_def_id.to_def_id());
        let args = mir_ty::EarlyBinder::bind(args).instantiate(tcx, fresh);
        free_projections(&infcx, args)
    };
    let spec_args = fresh(spec.local_def_id, spec_args);
    let other_args = fresh(other.local_def_id, other_args);
    unify_args(&infcx, spec_args, other_args)
}

/// Unifies two argument lists of one item in `infcx`, lifetimes left out.
fn unify_args<'tcx>(
    infcx: &rustc_infer::infer::InferCtxt<'tcx>,
    args: mir_ty::GenericArgsRef<'tcx>,
    other: mir_ty::GenericArgsRef<'tcx>,
) -> bool {
    let cause = rustc_infer::traits::ObligationCause::dummy();
    let at = infcx.at(&cause, mir_ty::ParamEnv::empty());
    args.iter().zip(other.iter()).all(|(a, b)| {
        a.as_region().is_some()
            || at
                .eq(rustc_infer::infer::DefineOpaqueTypes::No, a, b)
                .is_ok()
    })
}

/// `args` with each projection and unevaluated constant in it (`<B as Out>::O`) replaced by a
/// variable of `infcx`: an instance may normalize it to anything.
fn free_projections<'tcx>(
    infcx: &rustc_infer::infer::InferCtxt<'tcx>,
    args: mir_ty::GenericArgsRef<'tcx>,
) -> mir_ty::GenericArgsRef<'tcx> {
    use mir_ty::TypeFoldable as _;

    args.fold_with(&mut mir_ty::BottomUpFolder {
        tcx: infcx.tcx,
        ty_op: |ty| match ty.kind() {
            mir_ty::TyKind::Alias(..) => infcx.next_ty_var(rustc_span::DUMMY_SP),
            _ => ty,
        },
        lt_op: |lt| lt,
        ct_op: |ct| match ct.kind() {
            mir_ty::ConstKind::Unevaluated(_) => infcx.next_const_var(rustc_span::DUMMY_SP),
            _ => ct,
        },
    })
}

/// The bounds an extern spec puts on its type parameters by traits of its own, and the associated
/// types those fix. `Model` is left out: it is assumed of every type parameter.
fn is_spec_bound(clause: mir_ty::Clause<'_>, model_trait: DefId) -> bool {
    if clause.as_projection_clause().is_some() {
        return true;
    }
    clause.as_trait_clause().is_some_and(|clause| {
        let trait_def_id = clause.skip_binder().trait_ref.def_id;
        trait_def_id.is_local() && trait_def_id != model_trait
    })
}

/// Whether spec bounds (see [`is_spec_bound`]) hold in the environment of `caller_def_id`, with
/// `premises`, the bounds it takes from the extern spec of the trait method it implements
/// ([`Analyzer::trait_spec_premises`]).
/// Returns those that do not follow from the caller's where-clauses at a type parameter or an
/// unresolved projection, or the first that fails.
///
/// A spec stated through a trait (`I: IteratorSpec`) says nothing about a type that does not
/// implement it, so a call at such a type finds no specification. At a type parameter the caller
/// states the bound, as in Creusot, and rustc checks it at every instantiation; one it does not
/// state is reported ([`Analyzer::report_unstated_spec_bound`]). `ModelEq`, which Thrust decides
/// from a type's structure and no impl states, is assumed there instead, and
/// [`Analyzer::check_reused_spec_bounds`] checks it at each instance that reuses the contract.
///
/// `Model` and its `PartialEq` are assumed of every type parameter of the caller, as a spec
/// assumes them of its own: they are what a bound like `usize: SliceIndexSpec<T>` needs of `T`.
fn classify_spec_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    clauses: impl IntoIterator<Item = mir_ty::Clause<'tcx>>,
    caller_def_id: DefId,
    premises: &[mir_ty::Clause<'tcx>],
    model_ty: DefId,
) -> Result<Vec<mir_ty::Clause<'tcx>>, mir_ty::Clause<'tcx>> {
    use rustc_infer::infer::TyCtxtInferExt as _;

    let env = model_assuming_env(tcx, caller_def_id, model_ty);
    // A bound is decided normalized (`trait_bound`), so a premise joins the environment so too:
    // `B: FromIteratorSpec<<Up as Iterator>::Item>` as `B: FromIteratorSpec<i64>`.
    let premises = premises.iter().map(|&premise| {
        tcx.try_normalize_erasing_regions(env, premise)
            .unwrap_or(premise)
    });
    let caller_bounds = env.param_env.caller_bounds().iter().chain(premises);
    let typing_env = mir_ty::TypingEnv {
        param_env: mir_ty::ParamEnv::new(tcx.mk_clauses_from_iter(caller_bounds)),
        ..env
    };
    let infcx = tcx.infer_ctxt().build(typing_env.typing_mode);
    let mut assumed = Vec::new();
    for clause in clauses {
        let bound = match clause.as_projection_clause() {
            Some(projection) => projection_bound(tcx, typing_env, projection.skip_binder()),
            None if is_model_eq_clause(tcx, clause) => {
                model_eq_bound(tcx, typing_env, tcx.parent(model_ty), clause)
            }
            None => trait_bound(tcx, &infcx, typing_env, clause),
        };
        match bound {
            SpecBound::Holds => {}
            SpecBound::Assumed => assumed.push(clause),
            SpecBound::Fails => return Err(clause),
        }
    }
    Ok(assumed)
}

/// Where a spec bound that `root` needs is stated.
enum BoundSite {
    /// In the where-clause of this item: a function, or the trait impl it is a method of.
    Item(DefId),
    /// In the declaration of the method of a crate trait that `root`, a trait impl's method,
    /// implements, and then in `root`'s own: the bound names the method's own type parameters,
    /// which a trait impl's method cannot bound beyond its trait's declaration (E0276).
    TraitMethod(DefId),
    /// Nowhere: as `TraitMethod`, for a method of a trait of another crate.
    Unstatable,
}

/// Where `root` states `clause`: the trait impl `root` is a method of when every type parameter
/// `clause` names is the impl's, the trait's declaration of the method when it names the method's
/// own, and `root` itself otherwise.
fn bound_site<'tcx>(tcx: TyCtxt<'tcx>, root: DefId, clause: mir_ty::Clause<'tcx>) -> BoundSite {
    let generics = tcx.generics_of(root);
    let Some(parent) = generics.parent else {
        return BoundSite::Item(root);
    };
    if tcx.def_kind(parent) != (rustc_hir::def::DefKind::Impl { of_trait: true }) {
        return BoundSite::Item(root);
    }
    let parent_count = generics.parent_count as u32;
    let fixed = clause
        .as_projection_clause()
        .and_then(|pred| pred.skip_binder().term.as_type())
        .map(mir_ty::GenericArg::from);
    let own_param = clause_args(&clause).into_iter().chain(fixed).any(|arg| {
        arg.walk().any(|arg| {
            arg.as_type().is_some_and(
                |ty| matches!(ty.kind(), mir_ty::TyKind::Param(p) if p.index >= parent_count),
            )
        })
    });
    if !own_param {
        return BoundSite::Item(parent);
    }
    match tcx.associated_item(root).trait_item_def_id {
        Some(method) if method.is_local() => BoundSite::TraitMethod(method),
        _ => BoundSite::Unstatable,
    }
}

/// `clause` as a user writes it in a where-clause: a fixed associated type as
/// `I: Iterator<Item = usize>` rather than `<I as Iterator>::Item == usize`.
fn bound_text<'tcx>(tcx: TyCtxt<'tcx>, clause: mir_ty::Clause<'tcx>) -> String {
    let Some(projection) = clause.as_projection_clause() else {
        return clause.to_string();
    };
    let projection = projection.skip_binder();
    let trait_ref = projection.projection_term.trait_ref(tcx);
    let args: Vec<String> = trait_ref
        .args
        .iter()
        .skip(1)
        .map(|arg| arg.to_string())
        .chain([format!(
            "{} = {}",
            tcx.item_name(projection.projection_term.def_id),
            projection.term
        )])
        .collect();
    format!(
        "{}: {}<{}>",
        trait_ref.self_ty(),
        tcx.def_path_str(trait_ref.def_id),
        args.join(", ")
    )
}

fn trait_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    infcx: &rustc_infer::infer::InferCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    clause: mir_ty::Clause<'tcx>,
) -> SpecBound {
    use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt as _;
    use rustc_trait_selection::traits::{Obligation, ObligationCause};

    // A higher-ranked bound (`for<'a> &'a T: Tr`) is read with its bound regions erased, which
    // trait selection modulo regions decides as it decides the bound.
    let pred = clause.as_trait_clause().unwrap();
    let trait_ref = tcx.instantiate_bound_regions_with_erased(pred).trait_ref;
    let Ok(trait_ref) = tcx.try_normalize_erasing_regions(typing_env, trait_ref) else {
        return SpecBound::Assumed;
    };
    let obligation = Obligation::new(
        tcx,
        ObligationCause::dummy(),
        typing_env.param_env,
        trait_ref,
    );
    if infcx.predicate_must_hold_modulo_regions(&obligation) {
        return SpecBound::Holds;
    }
    if matches!(
        trait_ref.self_ty().kind(),
        mir_ty::TyKind::Param(_) | mir_ty::TyKind::Alias(..)
    ) {
        SpecBound::Assumed
    } else {
        SpecBound::Fails
    }
}

/// Whether an associated type a spec's bound fixes (`R: IntoSliceIdx<I, [T], Output = usize>`)
/// is that type at the arguments the spec was bound to. A spec's contract is stated for the type it
/// fixes: at another one the target's result is not the one the contract describes. A projection
/// that stays unresolved is assumed, like a bound on a type parameter.
fn projection_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    projection: mir_ty::ProjectionPredicate<'tcx>,
) -> SpecBound {
    let normalize = |term| tcx.try_normalize_erasing_regions(typing_env, term).ok();
    let (Some(actual), Some(fixed)) = (
        normalize(projection.projection_term.to_term(tcx)),
        normalize(projection.term),
    ) else {
        return SpecBound::Assumed;
    };
    if actual == fixed {
        return SpecBound::Holds;
    }
    let unresolved = actual.as_type().is_some_and(|ty| {
        matches!(
            ty.kind(),
            mir_ty::TyKind::Param(_) | mir_ty::TyKind::Alias(..)
        )
    });
    if unresolved {
        SpecBound::Assumed
    } else {
        SpecBound::Fails
    }
}

/// The environment a predicate call in `owner_fn_id` is resolved in: the owner's own, with `Model`
/// assumed of its type parameters as a spec assumes it, so that a call on a concrete type is
/// resolved to the impl's predicate even when the impl needs `T: Model` of a type parameter `T`.
pub(super) fn predicate_typing_env<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_fn_id: DefId,
    model_ty: Option<DefId>,
) -> mir_ty::TypingEnv<'tcx> {
    match model_ty {
        Some(model_ty) => model_assuming_env(tcx, owner_fn_id, model_ty),
        None => mir_ty::TypingEnv::post_analysis(tcx, owner_fn_id),
    }
}

fn model_assuming_env<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller_def_id: DefId,
    model_ty: DefId,
) -> mir_ty::TypingEnv<'tcx> {
    use mir_ty::Upcast as _;
    let env = mir_ty::TypingEnv::post_analysis(tcx, caller_def_id);
    let model_trait = tcx.parent(model_ty);
    let Some(eq_trait) = tcx.lang_items().eq_trait() else {
        return env;
    };
    let generics = tcx.generics_of(caller_def_id);
    let assumed = (0..generics.count())
        .map(|idx| generics.param_at(idx, tcx))
        .filter(|param| matches!(param.kind, mir_ty::GenericParamDefKind::Type { .. }))
        .map(|param| tcx.mk_param_from_def(param).expect_ty())
        .flat_map(|ty| {
            let model = mir_ty::Ty::new_projection(tcx, model_ty, [ty]);
            [
                mir_ty::TraitRef::new(tcx, model_trait, [ty]).upcast(tcx),
                mir_ty::TraitRef::new(tcx, eq_trait, [model, model]).upcast(tcx),
            ]
        });
    let clauses = tcx.mk_clauses_from_iter(env.param_env.caller_bounds().iter().chain(assumed));
    mir_ty::TypingEnv {
        param_env: mir_ty::ParamEnv::new(clauses),
        ..env
    }
}

/// The supertrait bounds `bound` implies (`T: PartialOrd` of `T: Ord`), which a callee bounded by
/// `bound` may rely on too.
pub(super) fn supertrait_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    bound: mir_ty::TraitRef<'tcx>,
) -> Vec<mir_ty::TraitRef<'tcx>> {
    tcx.explicit_super_predicates_of(bound.def_id)
        .iter_instantiated_copied(tcx, bound.args)
        .filter_map(|(clause, _)| clause.as_trait_clause())
        .map(|pred| tcx.instantiate_bound_regions_with_erased(pred).trait_ref)
        .collect()
}

/// How deeply the types in `arg` nest.
pub(super) fn type_depth(arg: mir_ty::GenericArg<'_>) -> usize {
    let mut walker = arg.walk();
    walker.next();
    let mut depth = 0;
    while let Some(child) = walker.next() {
        depth = depth.max(type_depth(child));
        walker.skip_current_subtree();
    }
    depth + 1
}

/// The generic arguments of a trait or projection clause, which [`type_depth`] measures.
fn clause_args<'tcx>(clause: &mir_ty::Clause<'tcx>) -> Vec<mir_ty::GenericArg<'tcx>> {
    if let Some(pred) = clause.as_trait_clause() {
        return pred.skip_binder().trait_ref.args.to_vec();
    }
    if let Some(pred) = clause.as_projection_clause() {
        return pred.skip_binder().projection_term.args.to_vec();
    }
    Vec::new()
}

/// A trait method at generic arguments.
type MethodCall<'tcx> = (DefId, mir_ty::GenericArgsRef<'tcx>);

/// A def whose generic contract is reused at generic arguments, and the caller that reuses it.
type ReusedInstance<'tcx> = (DefId, mir_ty::GenericArgsRef<'tcx>, DefId);

/// `call`, recorded in a generic def, at the def's `args`. At concrete arguments its projections
/// are normalized, as in a call written there.
fn instantiate_method_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    (method, method_args): MethodCall<'tcx>,
    args: mir_ty::GenericArgsRef<'tcx>,
) -> MethodCall<'tcx> {
    use mir_ty::TypeVisitableExt as _;

    let method_args = mir_ty::EarlyBinder::bind(method_args).instantiate(tcx, args);
    if method_args.has_param() {
        return (method, method_args);
    }
    (method, normalize_closed(tcx, method, method_args))
}

/// `args` of `method`, without type parameters, with their projections normalized. Ones that do
/// not normalize stop the analysis: which contract covers them cannot be told.
fn normalize_closed<'tcx>(
    tcx: TyCtxt<'tcx>,
    method: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
) -> mir_ty::GenericArgsRef<'tcx> {
    tcx.try_normalize_erasing_regions(mir_ty::TypingEnv::fully_monomorphized(), args)
        .unwrap_or_else(|_| {
            tcx.dcx().fatal(format!(
                "the type arguments of `{}` do not normalize",
                tcx.def_path_str_with_args(method, args),
            ))
        })
}

/// The trait bounds `def_id` puts on `args`, its own and its parent's.
pub fn trait_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
) -> Vec<mir_ty::TraitRef<'tcx>> {
    tcx.predicates_of(def_id)
        .instantiate(tcx, args)
        .predicates
        .into_iter()
        .filter_map(|clause| clause.as_trait_clause())
        .filter(|pred| pred.skip_binder().polarity == mir_ty::PredicatePolarity::Positive)
        .map(|pred| tcx.instantiate_bound_regions_with_erased(pred).trait_ref)
        .map(|trait_ref| tcx.erase_regions(trait_ref))
        .collect()
}

/// The generic arguments of the trait method that the impl method `def_id` implements, at the
/// impl method's `generic_args`, written under `owner`: the trait's arguments of the impl at those
/// arguments, followed by the method's own. The impl may write a projection there
/// (`impl<I: Iterator> Tr<I::Item> for Ad<I>`), which a spec's `Tr<i64>` does not unify with, so
/// they are normalized as the arguments of a call under `owner` are; one that only an instance
/// normalizes is left. `None` when `def_id` is not a method of a trait impl.
pub fn trait_item_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    owner: DefId,
) -> Option<mir_ty::GenericArgsRef<'tcx>> {
    let impl_did = tcx.parent(def_id);
    if tcx.def_kind(impl_did) != (rustc_hir::def::DefKind::Impl { of_trait: true }) {
        return None;
    }
    let trait_ref = tcx.impl_trait_ref(impl_did)?.instantiate(tcx, generic_args);
    let own_args = generic_args
        .iter()
        .skip(tcx.generics_of(def_id).parent_count);
    let args = tcx.mk_args_from_iter(trait_ref.args.iter().chain(own_args));
    let typing_env = mir_ty::TypingEnv::post_analysis(tcx, owner);
    Some(super::normalize(tcx, typing_env, args))
}

impl<'tcx> Analyzer<'tcx> {
    /// The index of the spec of `def_id`, a std trait's method, that covers a call at
    /// `generic_args` made in `caller_def_id`, as [`Analyzer::def_ty_with_args`] picks it, without
    /// recording the spec bounds the call would assume.
    pub(super) fn covering_spec(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<usize> {
        let Some(DefTy::Deferred(specs)) = self.defs.get(&def_id) else {
            return None;
        };
        specs.iter().position(|spec| {
            self.covered_spec_args(spec, generic_args, caller_def_id)
                .is_some()
        })
    }

    /// Which contract of `method`, a trait method or a std function, applies at `args`, written
    /// under `owner`: the extern spec that covers them, or its one contract (`0`), which applies
    /// at every type.
    fn applying_contract(
        &self,
        method: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        owner: DefId,
    ) -> Option<usize> {
        match self.defs.get(&method)? {
            DefTy::Deferred(_) => self.covering_spec(method, args, owner),
            DefTy::Generic(_) | DefTy::Concrete(..) => Some(0),
        }
    }

    /// The contract ([`Self::applying_contract`]) of the trait method that the crate impl's
    /// `impl_method` implements, at the impl method's `args`, written under `owner`.
    fn trait_contract_of_impl(
        &self,
        impl_method: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        owner: DefId,
    ) -> Option<usize> {
        let trait_item = self
            .tcx
            .opt_associated_item(impl_method)?
            .trait_item_def_id?;
        let trait_args = trait_item_args(self.tcx, impl_method, args, owner)?;
        self.applying_contract(trait_item, trait_args, owner)
    }

    /// [`Self::trait_contract_of_impl`] over the impl method's own type parameters: the contract
    /// its body, or the contract it writes, is proved against once for every instance
    /// (`check_impl_contracts` in [`super::crate_`]).
    fn trait_contract_over_params(&self, impl_method: DefId) -> Option<usize> {
        let identity = mir_ty::GenericArgs::identity_for_item(self.tcx, impl_method);
        self.trait_contract_of_impl(impl_method, identity, impl_method)
    }

    /// Whether `impl_method`, typed at `impl_args` in `caller_def_id`, has there a contract other
    /// than the one of the trait method `(method, args)` that a call resolved to it was given.
    pub fn typed_by_another_contract(
        &self,
        (method, args): MethodCall<'tcx>,
        (impl_method, impl_args): MethodCall<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        self.trait_contract_of_impl(impl_method, impl_args, caller_def_id)
            != self.applying_contract(method, args, caller_def_id)
    }

    /// Whether no extern spec of `def_id` covers `generic_args`, written in `owner`, and one may
    /// cover the same call written at other arguments, so that the two would take different
    /// contracts: an instance of `generic_args`, or arguments `generic_args` is an instance of. The
    /// spec's own call unifies with them, the type parameters and the projections of both free, and
    /// no bound of the spec is ruled out there (`It<A>: IteratorSpec` where only `It<i64>`
    /// implements it). `ModelEq`, which no impl states, counts as one that may hold. A spec whose
    /// own call names no projection covers whatever is an instance of a call it covers.
    pub(super) fn covers_only_some_instances(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner: DefId,
    ) -> bool {
        use mir_ty::TypeVisitableExt as _;
        use rustc_infer::infer::TyCtxtInferExt as _;
        use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt as _;
        use rustc_trait_selection::traits::{Obligation, ObligationCause};

        let tcx = self.tcx;
        let (Some(DefTy::Deferred(specs)), Some(model_ty)) =
            (self.defs.get(&def_id), self.def_ids().model_ty())
        else {
            return false;
        };
        if self.covering_spec(def_id, generic_args, owner).is_some() {
            return false;
        }
        specs.iter().any(|spec| {
            let Some(target_args) = spec.target_args else {
                return true;
            };
            if !generic_args.has_param() && !target_args.has_aliases() {
                return false;
            }
            let infcx = tcx
                .infer_ctxt()
                .build(mir_ty::TypingMode::non_body_analysis());
            let fresh = |item| infcx.fresh_args_for_item(rustc_span::DUMMY_SP, item);
            let at = |args, params| {
                let args = mir_ty::EarlyBinder::bind(args).instantiate(tcx, params);
                free_projections(&infcx, args)
            };
            let spec_params = fresh(spec.local_def_id.to_def_id());
            let spec_args = at(target_args, spec_params);
            let named_args = at(generic_args, fresh(owner));
            unify_args(&infcx, spec_args, named_args)
                && tcx
                    .predicates_of(spec.local_def_id)
                    .instantiate(tcx, spec_params)
                    .predicates
                    .into_iter()
                    .filter(|clause| {
                        is_spec_bound(*clause, tcx.parent(model_ty))
                            && !is_model_eq_clause(tcx, *clause)
                    })
                    .all(|clause| {
                        infcx.predicate_may_hold(&Obligation::new(
                            tcx,
                            ObligationCause::dummy(),
                            mir_ty::ParamEnv::empty(),
                            clause,
                        ))
                    })
        })
    }

    /// The trait method whose contract applies to the crate impl's method `def_id`, at the impl's own
    /// type parameters: one a local trait writes, or an extern spec that covers the impl, such as
    /// `Iterator::next`'s for a type implementing `IteratorSpec`. `None` when the trait writes no
    /// contract, or its spec covers only some instances of `def_id`: each read of it there is
    /// checked ([`Self::check_contract_read`]), so `None` hides none.
    pub fn covering_trait_contract(&self, def_id: DefId) -> Option<DefId> {
        let trait_item = self.tcx.opt_associated_item(def_id)?.trait_item_def_id?;
        if !self.trait_method_contract_written(trait_item) {
            return None;
        }
        // A local trait's `#[thrust::callable]` method without a body registers no type.
        let is_callable_only = trait_item.is_local() && !self.defs.contains_key(&trait_item);
        (is_callable_only || self.trait_contract_over_params(def_id).is_some())
            .then_some(trait_item)
    }

    /// The bounds, as written in a where-clause, under which the trait's contract covers the crate
    /// impl's method `def_id` and that the impl does not state (`T: Good` of
    /// `impl<T: Model> Tr for T`): the impl has that contract only where they hold.
    pub fn unstated_bounds_of_trait_contract(&self, def_id: DefId) -> Vec<String> {
        self.trait_spec_premises(def_id)
            .into_iter()
            .filter(|clause| !is_model_eq_clause(self.tcx, *clause))
            .map(|clause| bound_text(self.tcx, clause))
            .collect()
    }

    /// Whether every extern spec of the std trait method `trait_item` is `#[thrust::callable]`: it
    /// says only that a call does not panic (`Default::default`), and an impl may write what the
    /// method returns.
    pub fn trait_specs_leave_contract_to_impls(&self, trait_item: DefId) -> bool {
        let Some(DefTy::Deferred(specs)) = self.defs.get(&trait_item) else {
            return false;
        };
        !trait_item.is_local()
            && specs.iter().all(|spec| {
                annot::has_thrust_attr(
                    self.tcx,
                    spec.local_def_id.to_def_id(),
                    &annot::callable_path(),
                )
            })
    }

    /// Whether `def_id`, a crate impl's method that overrides a trait method with an extern spec,
    /// has at `generic_args` another contract of the trait's, or none, than over its own type
    /// parameters: `Iterator::sum`'s covers only `S = usize`. A method without a contract of its own
    /// has the trait's contract at the arguments it is analyzed at
    /// (`local_def::Analyzer::expected_ty`), so its body, verified once over its type parameters
    /// against another contract, was not checked against the one a call at `generic_args` takes.
    /// Creusot checks once, at the impl, that an impl's method refines its trait's contract,
    /// since a spec there is generic; a spec that exists only at an instance is checked there.
    pub(super) fn takes_narrower_trait_spec(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        self.trait_contract_of_impl(def_id, generic_args, caller_def_id)
            != self.trait_contract_over_params(def_id)
    }

    /// Whether a use of the generic `def_id` at `generic_args` takes a contract that the check of its
    /// body over its type parameters does not cover, so that the body is checked at the instance.
    pub(super) fn is_checked_at_instance(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        self.takes_narrower_trait_spec(def_id, generic_args, caller_def_id)
            || self.has_other_model_at_instance(def_id, generic_args, caller_def_id)
    }

    /// Checks the crate's override `(override_def_id, override_args)` of the trait method `method`,
    /// whose contract was read there, when the override's analysis over its own type parameters
    /// does not prove it: the override is typed at the instance ([`Analyzer::def_ty_with_args`]),
    /// which analyzes its body there against its contract (the trait's spec, or a spec of its own
    /// such as an extern spec at that instance), and that contract must refine the one read.
    fn check_override_at_instance(
        &mut self,
        method: MethodCall<'tcx>,
        (override_def_id, override_args): MethodCall<'tcx>,
        caller_def_id: DefId,
    ) {
        let Some(override_ty) =
            self.def_ty_with_args(override_def_id, override_args, caller_def_id)
        else {
            self.tcx.dcx().fatal(format!(
                "thrust: no specification of `{}`, which `{}` runs through a call of `{}` at a \
                 type parameter",
                self.tcx
                    .def_path_str_with_args(override_def_id, override_args),
                self.tcx.def_path_str(caller_def_id),
                self.tcx.def_path_str(method.0),
            ));
        };
        self.check_refines_dispatched_spec(override_ty, method, caller_def_id);
    }

    /// Checks `impl_method`, of an impl in a crate Thrust does not analyze, which the body of the
    /// generic def `taken_in`, used by `caller_def_id`, reached by calling the trait method `method`
    /// at a type parameter with the trait's contract. Nothing checks the impl's body against that
    /// contract, so an extern spec of the impl's method must say what it does, and refine it.
    fn check_foreign_impl_at_instance(
        &mut self,
        method: MethodCall<'tcx>,
        impl_method: MethodCall<'tcx>,
        (taken_in, caller_def_id): (DefId, DefId),
    ) {
        let (impl_def_id, impl_args) = impl_method;
        let Some(impl_ty) = self.def_ty_with_args(impl_def_id, impl_args, caller_def_id) else {
            let tcx = self.tcx;
            let trait_method = tcx.def_path_str(method.0);
            let impl_method = tcx.def_path_str_with_args(impl_def_id, impl_args);
            let caller = tcx.def_path_str(caller_def_id);
            let through = if taken_in == caller_def_id {
                String::new()
            } else {
                format!("uses `{}`, which ", tcx.def_path_str(taken_in))
            };
            let message = format!(
                "`{caller}` {through}reaches a call of `{trait_method}` with the trait's \
                 contract, at `{impl_method}` of another crate, which nothing checks against it",
            );
            tcx.dcx()
                .struct_span_fatal(tcx.def_span(caller_def_id), message)
                .with_help(format!(
                    "write an extern spec of `{impl_method}` (`#[thrust::extern_spec_fn]`), which \
                     then is assumed of it and must refine the contract of `{trait_method}`"
                ))
                .emit()
        };
        self.check_refines_dispatched_spec(impl_ty, method, caller_def_id);
    }

    /// Relates `impl_ty`, the type of the impl's method that a call of the trait method `method`
    /// at a type parameter runs at an instance, to the trait's spec, which the call took.
    fn check_refines_dispatched_spec(
        &mut self,
        impl_ty: rty::RefinedType,
        (method, method_args): MethodCall<'tcx>,
        caller_def_id: DefId,
    ) {
        let spec_ty = self
            .def_ty_with_args(method, method_args, caller_def_id)
            .expect("the spec the dispatched call took");
        self.check_refines_spec(impl_ty, spec_ty, (method, method_args), caller_def_id);
    }

    /// Relates `impl_ty` to `spec_ty`, the type of the trait method `method` at `method_args`, used
    /// under `caller_def_id`.
    fn check_refines_spec(
        &mut self,
        impl_ty: rty::RefinedType,
        spec_ty: rty::RefinedType,
        (method, method_args): MethodCall<'tcx>,
        caller_def_id: DefId,
    ) {
        tracing::info!(
            ?method,
            ?method_args,
            impl_ty = %impl_ty.display(),
            spec_ty = %spec_ty.display(),
            "impl method against the spec of the trait method"
        );
        // The method has the contract that was read, which refines itself.
        if impl_ty == spec_ty {
            return;
        }
        // No body that names the enums of the signature may be analyzed (`THRUST_VERIFY_ONLY`), yet
        // the query declares their datatypes.
        let sig = self.tcx.fn_sig(method).instantiate(self.tcx, method_args);
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, caller_def_id);
        let sig = super::normalize(self.tcx, typing_env, sig.skip_binder());
        self.register_enum_defs(
            sig.inputs_and_output,
            self.type_builder(self.def_ids(), caller_def_id),
        );
        let clauses = rty::relate_refining_function_type(
            impl_ty.ty.as_function().unwrap(),
            spec_ty.ty.as_function().unwrap(),
            Some(&self.enum_defs),
        );
        self.extend_clauses(clauses);
    }

    /// The generic arguments of `spec` at a call of its target at `generic_args`, or `None` when
    /// the spec does not cover the call.
    ///
    /// A def_id key can be a blanket impl shared by more instantiations than an extern spec's own
    /// tail call covers (e.g. `Vec::index` at some `Idx` other than the `usize`
    /// `_extern_spec_vec_index` calls it at). Handing such a call that spec's contract would relate
    /// its result to whatever the spec's own body happens to return, regardless of the real `Idx`
    /// here.
    pub(super) fn spec_args(
        &self,
        spec: &DeferredDefTy<'tcx>,
        target: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<mir_ty::GenericArgsRef<'tcx>> {
        let (bound, unproven) = self.covered_spec_args(spec, generic_args, caller_def_id)?;
        let (model_eq, unstated): (Vec<_>, Vec<_>) = unproven
            .into_iter()
            .partition(|clause| is_model_eq_clause(self.tcx, *clause));
        self.record_assumed_spec_bounds(caller_def_id, model_eq);
        for clause in unstated {
            self.report_unstated_spec_bound(target, generic_args, caller_def_id, clause);
        }
        Some(bound)
    }

    /// Reports, once per typeck root, a spec bound that a call of `target` needs at a type
    /// parameter of `caller_def_id` and that its where-clauses do not state, once per item that
    /// would state it ([`bound_site`]), at that item.
    fn report_unstated_spec_bound(
        &self,
        target: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
        clause: mir_ty::Clause<'tcx>,
    ) {
        let tcx = self.tcx;
        let root = tcx.typeck_root_def_id(caller_def_id);
        let clause = tcx.erase_regions(clause);
        let site = bound_site(tcx, root, clause);
        let key = match site {
            BoundSite::Item(item) | BoundSite::TraitMethod(item) => item,
            BoundSite::Unstatable => root,
        };
        if !self
            .spec_assumptions
            .unstated_spec_bounds
            .borrow_mut()
            .insert((key, clause))
        {
            return;
        }
        let bound = bound_text(tcx, clause);
        let needs = format!(
            "the specification of `{}`, which `{}` reaches, needs it",
            tcx.def_path_str_with_args(target, generic_args),
            tcx.def_path_str(root),
        );
        let (span, message, help) = match site {
            BoundSite::Item(item) => (
                tcx.def_span(item),
                format!(
                    "spec bound `{bound}` is not stated by `{}`: {needs}",
                    tcx.def_path_str(item)
                ),
                format!(
                    "add `{bound}` to the where-clause of `{}`",
                    tcx.def_path_str(item)
                ),
            ),
            BoundSite::TraitMethod(method) => (
                tcx.def_span(root),
                format!(
                    "spec bound `{bound}` is not stated by `{}`: {needs}",
                    tcx.def_path_str(root)
                ),
                format!(
                    "add `{bound}` to the where-clause of `{}`, the trait's declaration of this \
                     method, and then to this method's",
                    tcx.def_path_str(method)
                ),
            ),
            BoundSite::Unstatable => (
                tcx.def_span(root),
                format!(
                    "spec bound `{bound}` cannot be stated by `{}`: {needs}",
                    tcx.def_path_str(root)
                ),
                format!(
                    "the bound names the method's own type parameters, which only the declaration \
                     of `{}`, a trait method of another crate, could bound",
                    tcx.def_path_str(tcx.associated_item(root).trait_item_def_id.unwrap_or(root))
                ),
            ),
        };
        tcx.dcx()
            .struct_span_err(span, message)
            .with_help(help)
            .emit();
    }

    /// [`Self::spec_args`] with the spec bounds the caller's where-clauses do not give, neither
    /// recorded nor reported.
    pub(super) fn covered_spec_args(
        &self,
        spec: &DeferredDefTy<'tcx>,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<(mir_ty::GenericArgsRef<'tcx>, Vec<mir_ty::Clause<'tcx>>)> {
        let premises = self.trait_spec_premises(caller_def_id);
        self.covered_spec_args_under(spec, generic_args, caller_def_id, &premises)
    }

    /// [`Self::covered_spec_args`] with `premises` taken as the caller's trait spec premises.
    fn covered_spec_args_under(
        &self,
        spec: &DeferredDefTy<'tcx>,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
        premises: &[mir_ty::Clause<'tcx>],
    ) -> Option<(mir_ty::GenericArgsRef<'tcx>, Vec<mir_ty::Clause<'tcx>>)> {
        let Some(target_args) = spec.target_args else {
            return Some((generic_args, Vec::new()));
        };
        let bound = bind_spec_args(self.tcx, spec.local_def_id, target_args, generic_args)?;
        let Some(model_ty) = self.def_ids().model_ty() else {
            return Some((bound, Vec::new()));
        };
        let model_trait = self.tcx.parent(model_ty);
        let type_builder = self.type_builder(self.def_ids(), caller_def_id);
        let clauses = self
            .tcx
            .predicates_of(spec.local_def_id)
            .instantiate(self.tcx, bound)
            .predicates
            .into_iter()
            .filter(|clause| is_spec_bound(*clause, model_trait))
            .filter(|clause| {
                !derive::holds_by_generated_compares(
                    self.tcx,
                    &self.def_ids(),
                    &type_builder,
                    *clause,
                )
            });
        let assumed =
            classify_spec_bounds(self.tcx, clauses, caller_def_id, premises, model_ty).ok()?;
        Some((bound, assumed))
    }

    /// The premises of the crate impl method `owner` is in (its typeck root): the spec bounds that
    /// the extern spec of the trait method it implements leaves at its type parameters, when that
    /// spec covers the impl and none of its bounds fails there. Creusot puts the extra predicates
    /// of a trait method's extern spec in the environment of every impl of the method
    /// (`creusot/src/ctx.rs:462-476`), so that a bound on the method's own type parameters, which
    /// the impl cannot state (E0276), holds in its body. Every analyzed call of the trait method
    /// meets them ([`Self::spec_args`]), an analyzed call that runs the impl at an instance checks
    /// them there ([`Self::check_reused_spec_bounds`]), and an entry from code Thrust does not
    /// analyze is checked at its arguments ([`Self::check_trait_spec_premises_at_entry`]).
    pub(super) fn trait_spec_premises(&self, owner: DefId) -> Vec<mir_ty::Clause<'tcx>> {
        let root = self.tcx.typeck_root_def_id(owner);
        if let Some(premises) = self
            .spec_assumptions
            .trait_spec_premises
            .borrow()
            .get(&root)
        {
            return premises.clone();
        }
        let premises = self.uncached_trait_spec_premises(root);
        self.spec_assumptions
            .trait_spec_premises
            .borrow_mut()
            .insert(root, premises.clone());
        premises
    }

    /// Records the trait spec premises of every crate impl method as bounds its analysis assumes,
    /// before any body is analyzed: an analyzed call that runs the impl at an instance reuses the
    /// analysis made under them, so they are checked there ([`Self::check_reused_spec_bounds`]).
    pub fn record_trait_spec_premises(&self) {
        for (_, impls) in self.tcx.all_local_trait_impls(()) {
            for &impl_did in impls {
                for &item in self.tcx.associated_item_def_ids(impl_did.to_def_id()) {
                    if !matches!(self.tcx.def_kind(item), rustc_hir::def::DefKind::AssocFn) {
                        continue;
                    }
                    let premises = self.trait_spec_premises(item);
                    self.record_assumed_spec_bounds(item, premises);
                }
            }
        }
    }

    fn uncached_trait_spec_premises(&self, root: DefId) -> Vec<mir_ty::Clause<'tcx>> {
        if !root.is_local() {
            return Vec::new();
        }
        let Some(trait_item) = self
            .tcx
            .opt_associated_item(root)
            .and_then(|item| item.trait_item_def_id)
        else {
            return Vec::new();
        };
        let Some(DefTy::Deferred(specs)) = self.defs.get(&trait_item) else {
            return Vec::new();
        };
        let identity = mir_ty::GenericArgs::identity_for_item(self.tcx, root);
        let Some(trait_args) = trait_item_args(self.tcx, root, identity, root) else {
            return Vec::new();
        };
        // Where no spec covers the impl over its parameters its body assumes no premise.
        specs
            .iter()
            .find_map(|spec| {
                let (_, unproven) = self.covered_spec_args_under(spec, trait_args, root, &[])?;
                Some(unproven)
            })
            .unwrap_or_default()
    }

    /// Checks the trait spec premises of `callee` ([`Self::trait_spec_premises`]) at its
    /// arguments, where code Thrust does not analyze (`from`) runs it: nothing there establishes
    /// them, so each must hold of the concrete types.
    pub fn check_trait_spec_premises_at_entry(
        &self,
        callee: mir_ty::Instance<'tcx>,
        from: mir_ty::Instance<'tcx>,
    ) {
        let premises = self.trait_spec_premises(callee.def_id());
        let Some(model_ty) = self.def_ids().model_ty() else {
            return;
        };
        for premise in premises {
            let clause = mir_ty::EarlyBinder::bind(premise).instantiate(self.tcx, callee.args);
            let holds = classify_spec_bounds(self.tcx, [clause], callee.def_id(), &[], model_ty)
                .is_ok_and(|unproven| unproven.is_empty());
            if !holds {
                self.tcx.dcx().fatal(format!(
                    "spec bound not satisfied: `{}` runs `{}`, whose body assumes `{}` from the \
                     specification of the trait method it implements, and it does not hold there",
                    self.tcx.def_path_str_with_args(from.def_id(), from.args),
                    self.tcx
                        .def_path_str_with_args(callee.def_id(), callee.args),
                    bound_text(self.tcx, clause),
                ));
            }
        }
    }

    /// Records spec bounds assumed while analysing a body owned by `owner_fn_id`, under its typeck
    /// root: a closure's body is verified as part of the fn it is in. Returns whether any is new.
    fn record_assumed_spec_bounds(
        &self,
        owner_fn_id: DefId,
        clauses: Vec<mir_ty::Clause<'tcx>>,
    ) -> bool {
        let root = self.tcx.typeck_root_def_id(owner_fn_id);
        let mut assumed = self.spec_assumptions.assumed_spec_bounds.borrow_mut();
        let recorded = assumed.entry(root).or_default();
        let mut grew = false;
        for clause in clauses {
            let clause = self.tcx.erase_regions(clause);
            if !recorded.contains(&clause) {
                recorded.push(clause);
                grew = true;
            }
        }
        grew
    }

    /// Checks the `ModelEq` bounds each generic def's analysis assumed at its type parameters
    /// ([`classify_spec_bounds`]) at every instance that uses its contract as instantiated.
    ///
    /// Other spec bounds are stated by the caller and checked by rustc at its instantiations, as
    /// in Creusot. `ModelEq` has no impls to state, so it is assumed at the caller's type
    /// parameters and checked here at each instance, after every body is analysed, when all the
    /// assumptions are known. A bound still at a type parameter of the instance's caller is
    /// assumed by that caller in turn, until nothing new is assumed. A program with an instance
    /// at which a bound fails is rejected: the generic contract does not stand for it, and its
    /// body would call a spec that does not cover it, as a direct call there does.
    fn check_reused_spec_bounds(&mut self, seen: &mut HashSet<(mir_ty::Clause<'tcx>, DefId)>) {
        let Some(model_ty) = self.def_ids().model_ty() else {
            return;
        };
        self.propagate_reused(
            |this| &this.spec_assumptions.assumed_spec_bounds,
            |tcx, clause, args| mir_ty::EarlyBinder::bind(clause).instantiate(tcx, args),
            clause_args,
            seen,
            |this, clause, (def_id, generic_args, caller_def_id)| match classify_spec_bounds(
                this.tcx,
                [clause],
                caller_def_id,
                &this.trait_spec_premises(caller_def_id),
                model_ty,
            ) {
                Ok(assumed) => this.record_assumed_spec_bounds(caller_def_id, assumed),
                Err(clause) => this.tcx.dcx().fatal(format!(
                    "spec bound not satisfied: `{}` is verified generically under a spec \
                         bound at its type parameters, which does not hold at its instance \
                         `{}` used in `{}`: `{clause}`",
                    this.tcx.def_path_str(def_id),
                    this.tcx.def_path_str_with_args(def_id, generic_args),
                    this.tcx.def_path_str(caller_def_id),
                )),
            },
        );
    }

    /// Records that a body or a formula under `owner_fn_id` was given the contract the trait writes
    /// for its method `def_id` at `generic_args`, where nothing else checks the code that runs
    /// there against it: at type parameters, or in a formula, which may also take a std function's.
    pub fn record_dispatched_call(
        &self,
        owner_fn_id: DefId,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
    ) {
        self.record_contract_read(
            owner_fn_id,
            ContractRead {
                method: def_id,
                args: generic_args,
                reader: ContractReader::Code,
            },
        );
    }

    /// Records that a body under `owner_fn_id` puts the trait method `def_id` at `generic_args`
    /// into the vtable of a trait object of type `dyn_ty`, through which any body may call it.
    pub fn record_vtable_method(
        &self,
        owner_fn_id: DefId,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        dyn_ty: mir_ty::Ty<'tcx>,
    ) {
        self.record_contract_read(
            owner_fn_id,
            ContractRead {
                method: def_id,
                args: generic_args,
                reader: ContractReader::TraitObject(dyn_ty),
            },
        );
    }

    /// Records `read`, made under `owner_fn_id`. Returns whether it is new.
    fn record_contract_read(&self, owner_fn_id: DefId, read: ContractRead<'tcx>) -> bool {
        let root = self.tcx.typeck_root_def_id(owner_fn_id);
        let reader = match read.reader {
            ContractReader::TraitObject(ty) => {
                ContractReader::TraitObject(self.tcx.erase_regions(ty))
            }
            reader => reader,
        };
        let read = ContractRead {
            args: self.tcx.erase_regions(read.args),
            reader,
            ..read
        };
        let mut reads = self.spec_assumptions.contract_reads.borrow_mut();
        let recorded = reads.entry(root).or_default();
        if recorded.contains(&read) {
            return false;
        }
        recorded.push(read);
        true
    }

    /// Checks the code that runs where a trait method's contract was read at type parameters
    /// ([`ContractRead`]), at the arguments of each instance that reuses the contract of the body
    /// or formula that read it, to a fixpoint. A read still at a type parameter of the instance's
    /// caller is recorded for that caller in turn, and one recorded at concrete arguments (a
    /// formula at an instance) is checked there, whoever recorded it.
    fn check_contract_reads(&mut self, seen: &mut HashSet<(ContractRead<'tcx>, DefId)>) {
        for (read, owner) in self.closed_contract_reads() {
            if seen.insert((read, owner)) {
                self.check_contract_read(read, owner, owner);
            }
        }
        self.propagate_reused(
            |this| &this.spec_assumptions.contract_reads,
            |tcx, read, args| read.instantiate(tcx, args),
            ContractRead::type_args,
            seen,
            |this, read, (reused, _, caller_def_id)| {
                if read.has_param() {
                    return this.record_contract_read(caller_def_id, read);
                }
                this.check_contract_read(read, reused, caller_def_id)
            },
        );
    }

    /// The recorded reads at concrete arguments, each with the def it was recorded for, in the
    /// order of the defs in the crate.
    fn closed_contract_reads(&self) -> Vec<(ContractRead<'tcx>, DefId)> {
        let reads = self.spec_assumptions.contract_reads.borrow();
        let mut closed: Vec<_> = reads
            .iter()
            .flat_map(|(owner, reads)| reads.iter().map(|read| (*read, *owner)))
            .filter(|(read, _)| !read.has_param())
            .collect();
        closed.sort_by_key(|(_, owner)| (owner.krate, owner.index));
        closed
    }

    /// Checks `read`, of a contract at concrete arguments, against the code that runs there. Every
    /// recorded read is either proved at the instance or the program is refused: a lookup that
    /// finds nothing here contradicts the contract handed out where it was recorded, so it is an
    /// error, not a read with nothing to check.
    ///
    /// The code that runs is the trait's default body, typed where the contract was read; an impl
    /// of the crate, proved over its own type parameters or here
    /// ([`Self::check_impl_meets_contract`]); one of std, described by its spec, which rests on the
    /// crate's impls its bounds select ([`Self::check_bound_impls`]); or one of another crate,
    /// which needs an extern spec ([`Self::check_foreign_impl_at_instance`]). `taken_in` is the
    /// function that read the contract, used under `caller_def_id`. Returns whether something is
    /// left to check.
    fn check_contract_read(
        &mut self,
        read: ContractRead<'tcx>,
        taken_in: DefId,
        caller_def_id: DefId,
    ) -> bool {
        let method = read.method;
        let method_args = normalize_closed(self.tcx, method, read.args);
        let Some(contract) =
            self.contract_handed_out(read.reader, method, method_args, caller_def_id)
        else {
            return false;
        };
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let Ok(Some(instance)) =
            mir_ty::Instance::try_resolve(self.tcx, typing_env, method, method_args)
        else {
            self.tcx.dcx().fatal(format!(
                "`{}` relies on the contract of `{}`, whose code cannot be resolved to be checked \
                 against it",
                self.tcx.def_path_str(caller_def_id),
                self.tcx.def_path_str_with_args(method, method_args),
            ));
        };
        // What a trait object runs was checked where the object was made, which is a read of its
        // own (`ContractReader::TraitObject`).
        if let mir_ty::InstanceKind::Virtual(..) = instance.def {
            return false;
        }
        if super::is_unchecked_foreign_impl(self.tcx, method, instance.def_id()) {
            self.check_foreign_impl_at_instance(
                (method, method_args),
                (instance.def_id(), instance.args),
                (taken_in, caller_def_id),
            );
            return true;
        }
        if !instance.def_id().is_local() {
            let bounds = trait_bounds(self.tcx, instance.def_id(), instance.args);
            return self.check_bound_impls(caller_def_id, typing_env, bounds);
        }
        // An operation on models (`==` of `UIntN` with any integer) is code of formulas: it is
        // neither typed nor run.
        if annot::has_thrust_attr(self.tcx, instance.def_id(), &annot::model_operation_path()) {
            return false;
        }
        let ran = (instance.def_id(), instance.args);
        if instance.def_id() == method {
            return self.check_default_body(read.reader, ran, caller_def_id);
        }
        self.check_impl_meets_contract(
            (method, method_args),
            (contract, read.reader),
            ran,
            caller_def_id,
        )
    }

    /// Which contract of `method` ([`Self::applying_contract`]) `reader` was given at `args`, or
    /// `None` when it was given none. Stops when it was given one that does not cover `args`.
    fn contract_handed_out(
        &mut self,
        reader: ContractReader<'tcx>,
        method: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<usize> {
        let at_args = self.applying_contract(method, args, caller_def_id);
        match reader {
            ContractReader::Code => Some(
                at_args.unwrap_or_else(|| self.fatal_uncovered_read(method, args, caller_def_id)),
            ),
            // std.rs states in the bounds of a function's spec what it needs of an impl
            // (`I: IteratorSpec`), so where the trait's spec does not cover the impl the
            // function's spec does not rest on it.
            ContractReader::Std => at_args,
            // A call through an object that no contract covers stops where it is made
            // (`fatal_uncovered_instance` in `basic_block`), and an object made of this one is a
            // read of its own.
            ContractReader::TraitObject(dyn_ty) => {
                let object_args = self
                    .tcx
                    .mk_args_from_iter(std::iter::once(dyn_ty.into()).chain(args.iter().skip(1)));
                let object_args = normalize_closed(self.tcx, method, object_args);
                let given = self.applying_contract(method, object_args, caller_def_id)?;
                if at_args == Some(given) {
                    return at_args;
                }
                self.tcx.dcx().fatal(format!(
                    "`{}` makes a `{dyn_ty}` of a `{}`, and a call through it takes the contract \
                     of `{}`, which does not cover `{}`, the method that runs: write the extern \
                     spec so that it covers both, or neither",
                    self.tcx.def_path_str(caller_def_id),
                    args.type_at(0),
                    self.tcx.def_path_str(method),
                    self.tcx.def_path_str_with_args(method, args),
                ))
            }
        }
    }

    /// Stops at a contract of `method` that `caller_def_id` relies on, handed out at type
    /// parameters, and that does not cover `args`, their instance: through a projection
    /// (`T: Tr<<B as Out>::O>`), which at the instance is a type the spec's own call does not name.
    fn fatal_uncovered_read(
        &mut self,
        method: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> ! {
        // A `ModelEq` bound of the spec, assumed at the type parameters and false at the instance,
        // is reported as such.
        self.check_reused_spec_bounds(&mut HashSet::new());
        self.tcx.dcx().fatal(format!(
            "`{}` relies on the contract of `{}`, taken at type parameters, which does not cover \
             `{}`: write the extern spec over type parameters, not over a projection of one",
            self.tcx.def_path_str(caller_def_id),
            self.tcx.def_path_str(method),
            self.tcx.def_path_str_with_args(method, args),
        ))
    }

    /// Checks a trait's default body, `body`, under the contract read of its method. A contract the
    /// trait writes is proved once over the trait's type parameters, and so is reused here. One of
    /// an extern spec that covers some instances is proved of the body where the method is typed: a
    /// call or a formula typed it where it read the contract, and a trait object at a type parameter
    /// did not, so the body is typed here.
    fn check_default_body(
        &mut self,
        reader: ContractReader<'tcx>,
        (method, args): MethodCall<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        match self.defs.get(&method) {
            Some(DefTy::Generic(_)) => self.reuse_checked_method((method, args), caller_def_id),
            Some(DefTy::Deferred(_)) if matches!(reader, ContractReader::TraitObject(_)) => {
                let _ = self.def_ty_with_args(method, args, caller_def_id);
                true
            }
            _ => false,
        }
    }

    /// Checks that the crate impl's `impl_method` meets the contract of the trait's `method` that was
    /// read, the one of index `contract` ([`Self::applying_contract`]). Its analysis over its own
    /// type parameters proves that when the same contract covers them and no value has another
    /// `Model` at the instance; what that analysis assumed (`ModelEq` bounds, total methods) is
    /// checked at these arguments like those of any reused instance. Otherwise it is proved here
    /// ([`Self::check_override_at_instance`]), as it is of a method that is analyzed at each instance
    /// only.
    fn check_impl_meets_contract(
        &mut self,
        method: MethodCall<'tcx>,
        (contract, reader): (usize, ContractReader<'tcx>),
        impl_method: MethodCall<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        let same_contract = self.trait_contract_over_params(impl_method.0) == Some(contract);
        match self.defs.get(&impl_method.0) {
            // Without type parameters, so analyzed at its only instance.
            Some(DefTy::Concrete(..)) if same_contract => false,
            Some(DefTy::Generic(_))
                if same_contract
                    && !self.has_other_model_at_instance(
                        impl_method.0,
                        impl_method.1,
                        caller_def_id,
                    ) =>
            {
                // Std gives the method a closure of its own, which has no contract to analyze the
                // body at: the analysis over the type parameters is emitted
                // ([`Self::record_method_std_runs`]).
                if reader == ContractReader::Std && self.has_own_fn_mut_bound(impl_method.0) {
                    self.reuse_instance((impl_method.0, impl_method.1, caller_def_id))
                } else {
                    self.reuse_checked_method(impl_method, caller_def_id)
                }
            }
            _ => {
                let has_std_closure = impl_method.1.types().any(|ty| {
                    ty.walk().filter_map(|arg| arg.as_type()).any(
                        |ty| matches!(ty.kind(), mir_ty::TyKind::Closure(id, _) if !id.is_local()),
                    )
                });
                if has_std_closure {
                    self.tcx.dcx().fatal(format!(
                        "std runs `{}` at a closure of its own, where the check of its body over its \
                         type parameters does not prove the contract of `{}`, which is not supported",
                        self.tcx
                            .def_path_str_with_args(impl_method.0, impl_method.1),
                        self.tcx.def_path_str(method.0),
                    ));
                }
                self.check_override_at_instance(method, impl_method, caller_def_id);
                true
            }
        }
    }

    /// Reuses at `args` the contract of the crate's generic `method`, which its analysis over its
    /// type parameters proves.
    fn reuse_checked_method(
        &mut self,
        (method, args): MethodCall<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        // An `FnMut`-bounded impl method, by its own or its impl's parameters, is verified
        // at the concrete closures calls reach (D34), and its analysis over its type
        // parameters may not be emitted; this instance is found only now, so it is
        // analyzed here, as `check_total_method` analyzes an impl on the abstract path.
        if !fn_mut_bounded_params(self.tcx, method).is_empty() {
            self.analyze_per_instance_too(method);
            self.def_ty_with_args(method, args, caller_def_id);
            return true;
        }
        self.reuse_instance((method, args, caller_def_id))
    }

    /// Adds `reached` to the instances that reuse a generic def's contract. Returns whether it is
    /// new.
    fn reuse_instance(&self, reached: ReusedInstance<'tcx>) -> bool {
        let mut reused = self.reused_generic_instances.borrow_mut();
        if reused.contains(&reached) {
            return false;
        }
        reused.push(reached);
        true
    }

    /// Follows `bounds`, which a call of a std function or a trusted derive in `owner_fn_id`
    /// relies on, to the crate impls they select, whose methods at the selected arguments become
    /// reused instances ([`Self::reuse_impl_methods`]), and records for `owner_fn_id` the bounds
    /// at its type parameters. A std function's specification, the trait's or its own, holds
    /// only where the impls its trait bounds select meet their traits' specifications
    /// (`Option<W<F>>::clone` runs `W::clone`), which a generic impl method's analysis assumed of
    /// its own parameters. Each bound is followed through the nested obligations of the impl that
    /// trait selection picks for it, a std impl's, a crate impl's or a builtin one (the `Clone` of
    /// a tuple); a bound at a type parameter is followed at each instance that reuses the
    /// contract of the body ([`Self::check_reused_bound_impls`]).
    pub fn check_bound_impls(
        &self,
        owner_fn_id: DefId,
        typing_env: mir_ty::TypingEnv<'tcx>,
        bounds: Vec<mir_ty::TraitRef<'tcx>>,
    ) -> bool {
        let mut grew = false;
        let on_crate_impl = &mut |impl_def_id, args| {
            grew |= self.reuse_impl_methods(impl_def_id, args, owner_fn_id);
        };
        let at_params = self.select_bound_impls(owner_fn_id, typing_env, bounds, on_crate_impl);
        for bound in at_params {
            grew |= self.record_assumed_bound_impl(owner_fn_id, bound);
        }
        grew
    }

    /// Follows `bounds` through the impls trait selection picks for them in `typing_env`: each
    /// bound normalized, with its supertraits, through the nested obligations of a std impl, a
    /// crate impl (passed to `on_crate_impl` at its selected arguments) or a builtin one. Returns
    /// the bounds left at a type parameter. A bound that selects no impl, or one whose arguments
    /// stay unknown, stops the analysis.
    fn select_bound_impls(
        &self,
        owner_fn_id: DefId,
        typing_env: mir_ty::TypingEnv<'tcx>,
        bounds: Vec<mir_ty::TraitRef<'tcx>>,
        on_crate_impl: &mut dyn FnMut(DefId, mir_ty::GenericArgsRef<'tcx>),
    ) -> Vec<mir_ty::TraitRef<'tcx>> {
        use mir_ty::TypeVisitableExt as _;
        use rustc_infer::infer::TyCtxtInferExt as _;
        use rustc_middle::traits::ImplSource;
        use rustc_trait_selection::traits::{
            Obligation, ObligationCause, ObligationCtxt, SelectionContext,
        };

        let (infcx, param_env) = self.tcx.infer_ctxt().build_with_typing_env(typing_env);
        let mut selcx = SelectionContext::new(&infcx);
        let mut at_params = Vec::new();
        let mut visited = HashSet::new();
        let mut pending = bounds;
        while let Some(bound) = pending.pop() {
            let bound = self
                .tcx
                .try_normalize_erasing_regions(typing_env, bound)
                .unwrap_or(bound);
            if !visited.insert(bound) {
                continue;
            }
            pending.extend(supertrait_bounds(self.tcx, bound));
            let obligation = Obligation::new(self.tcx, ObligationCause::dummy(), param_env, bound);
            let (selected, nested) = match selcx.select(&obligation) {
                Ok(Some(ImplSource::UserDefined(data))) => {
                    (Some((data.impl_def_id, data.args)), data.nested)
                }
                Ok(Some(ImplSource::Builtin(_, nested))) => (None, nested),
                Ok(Some(ImplSource::Param(_))) => {
                    at_params.push(bound);
                    continue;
                }
                Err(_) | Ok(None) => self.tcx.dcx().fatal(format!(
                    "no impl of `{bound}` is selected for `{}`, whose callee relies on it",
                    self.tcx.def_path_str(owner_fn_id),
                )),
            };
            // A parameter of the impl that only an associated type fixes (`A` of
            // `impl<I: Iterator<Item = A>, A> Tr for Ad<I>`) is known once its bounds are solved.
            // rustc has proved them, so what fails to be solved here is left unknown.
            let solver = ObligationCtxt::new(&infcx);
            solver.register_obligations(nested.iter().cloned());
            let _ = solver.select_where_possible();
            let stop_if_unknown = |unknown: bool| {
                if unknown {
                    self.tcx.dcx().fatal(format!(
                        "the type arguments of the impl of `{bound}` that a callee of `{}` relies \
                         on are not known, which is not supported",
                        self.tcx.def_path_str(owner_fn_id),
                    ));
                }
            };
            if let Some((impl_def_id, args)) = selected.filter(|(id, _)| id.is_local()) {
                let args = self.tcx.erase_regions(infcx.resolve_vars_if_possible(args));
                stop_if_unknown(args.has_infer());
                on_crate_impl(impl_def_id, args);
            }
            // rustc proves the nested predicates that are not trait bounds: they select no code.
            for obligation in nested {
                let predicate = infcx.resolve_vars_if_possible(obligation.predicate);
                let Some(pred) = predicate.as_trait_clause() else {
                    continue;
                };
                let trait_ref = self
                    .tcx
                    .instantiate_bound_regions_with_erased(pred)
                    .trait_ref;
                let trait_ref = self.tcx.erase_regions(trait_ref);
                stop_if_unknown(trait_ref.has_infer());
                pending.push(trait_ref);
            }
        }
        at_params
    }

    /// Adds the methods of the crate's generic impl `impl_def_id`, at `impl_args`, to the instances
    /// that reuse a generic def's contract for `caller_def_id`. A std function whose specification
    /// rests on the impl runs its methods there and relies on the contracts of the trait's, so the
    /// assumptions their generic analysis made at the impl's parameters (total methods, contract
    /// reads, spec bounds) are checked at these arguments, as at a direct call, and at each instance
    /// of the caller when they name its type parameters ([`Self::record_reused_call`]). A contract
    /// of the trait's that covers only some instances of the impl is checked as where a call takes
    /// it ([`Self::check_contract_read`]). A method with type parameters of its own is recorded
    /// where std runs it, at the arguments std gives it ([`Self::record_method_std_runs`]). Returns
    /// whether an instance is new.
    fn reuse_impl_methods(
        &self,
        impl_def_id: DefId,
        impl_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        // Without type parameters, so the bodies are checked at their only instance.
        if impl_args.is_empty() {
            return false;
        }
        let mut grew = false;
        for &method in self.tcx.associated_item_def_ids(impl_def_id) {
            let own_generics = self.tcx.generics_of(method).own_requires_monomorphization();
            if !self.tcx.def_kind(method).is_fn_like() || own_generics {
                continue;
            }
            grew |= self.reuse_instance((method, impl_args, caller_def_id));
            grew |= self.record_reused_call(method, impl_args, caller_def_id);
            grew |= self.record_method_std_rests_on(caller_def_id, method, impl_args);
        }
        grew
    }

    /// Records that std code runs `callee`, a method of a crate impl with type parameters of its own
    /// (`sum::<S>`), as the walk from code Thrust does not analyze finds it
    /// ([`Self::unanalyzed_entries`]): the function called there rests on the trait's contract of the
    /// method at these arguments. A closure among them is std's, so the analysis of an
    /// `FnMut`-bounded method over its type parameters is emitted.
    pub fn record_method_std_runs(&self, callee: mir_ty::Instance<'tcx>) {
        let method = callee.def_id();
        let own_generics = self.tcx.generics_of(method).own_requires_monomorphization();
        if !own_generics || !super::is_trait_impl_method(self.tcx, method) {
            return;
        }
        if self.has_own_fn_mut_bound(method) {
            self.record_fn_mut_generic_reused(method);
        }
        self.record_method_std_rests_on(method, method, callee.args);
    }

    /// Records that a std function called under `owner_fn_id` rests on the std trait method that the
    /// crate impl's `method` implements, at the impl method's `args`. Returns whether it is new.
    fn record_method_std_rests_on(
        &self,
        owner_fn_id: DefId,
        method: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> bool {
        let trait_item = self
            .tcx
            .associated_item(method)
            .trait_item_def_id
            .expect("a method of a trait impl implements one of the trait's");
        // The one contract of a crate trait's method is proved over the impl's parameters, and a
        // method without a spec hands out none.
        if !matches!(self.defs.get(&trait_item), Some(DefTy::Deferred(_))) {
            return false;
        }
        let trait_args =
            trait_item_args(self.tcx, method, args, owner_fn_id).expect("a method of a trait impl");
        let read = ContractRead {
            method: trait_item,
            args: trait_args.extend_to(self.tcx, trait_item, |_, _| {
                self.tcx.lifetimes.re_erased.into()
            }),
            reader: ContractReader::Std,
        };
        self.record_contract_read(owner_fn_id, read)
    }

    fn record_assumed_bound_impl(&self, owner_fn_id: DefId, bound: mir_ty::TraitRef<'tcx>) -> bool {
        let root = self.tcx.typeck_root_def_id(owner_fn_id);
        let bound = self.tcx.erase_regions(bound);
        let mut assumed = self.spec_assumptions.assumed_bound_impls.borrow_mut();
        let recorded = assumed.entry(root).or_default();
        if recorded.contains(&bound) {
            return false;
        }
        recorded.push(bound);
        true
    }

    /// Checks at its own arguments each reused instance where a value has another `Model` than its
    /// generic analysis was made with ([`Analyzer::has_other_model_at_instance`]). A call is analyzed
    /// there when it is typed ([`Analyzer::def_ty_with_args`]), so these are the impl methods that a
    /// bound of a std function or a trusted derive selects ([`Self::reuse_impl_methods`]) and the
    /// calls of reused bodies ([`Self::expand_reused_calls`]). One that takes another contract there
    /// is a contract read ([`Self::check_contract_read`]). `checked` counts the instances looked at.
    fn check_reused_at_other_model(&mut self, checked: &mut usize) {
        loop {
            let instance = self
                .reused_generic_instances
                .borrow()
                .get(*checked)
                .copied();
            let Some((method, args, caller_def_id)) = instance else {
                return;
            };
            *checked += 1;
            if !self.has_other_model_at_instance(method, args, caller_def_id) {
                continue;
            }
            let Some(impl_ty) = self.def_ty_with_args(method, args, caller_def_id) else {
                continue;
            };
            let item = self.tcx.opt_associated_item(method);
            let trait_item = item.and_then(|item| item.trait_item_def_id);
            let trait_args = trait_item_args(self.tcx, method, args, caller_def_id);
            let Some(trait_method) = trait_item.zip(trait_args) else {
                continue;
            };
            let (trait_item, trait_args) = trait_method;
            if let Some(spec_ty) = self.def_ty_with_args(trait_item, trait_args, caller_def_id) {
                self.check_refines_spec(impl_ty, spec_ty, trait_method, caller_def_id);
            }
        }
    }

    /// Records that `caller_def_id` uses the contract of the generic `def_id` as instantiated at
    /// `generic_args` that name its type parameters, so that each instance of the caller uses it
    /// too ([`Self::expand_reused_calls`]). Returns whether it is new.
    pub(super) fn record_reused_call(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        use mir_ty::TypeVisitableExt as _;

        if !generic_args.has_param() || self.adts_with_model_of_some_instances().is_empty() {
            return false;
        }
        let root = self.tcx.typeck_root_def_id(caller_def_id);
        let call = (def_id, self.tcx.erase_regions(generic_args));
        let mut calls = self.spec_assumptions.reused_calls.borrow_mut();
        let recorded = calls.entry(root).or_default();
        if recorded.contains(&call) {
            return false;
        }
        recorded.push(call);
        true
    }

    /// Adds to the reused instances the generic defs that a reused generic body calls, at the
    /// instance's arguments, since a type may have another model there
    /// ([`Analyzer::has_other_model_at_instance`]) in the callee's body and not in the caller's:
    /// `outer::<X>` passes its `X` to `inner::<X>`, which hands a `W<X>` to an impl.
    fn expand_reused_calls(&mut self, seen: &mut HashSet<(MethodCall<'tcx>, DefId)>) {
        self.propagate_reused(
            |this| &this.spec_assumptions.reused_calls,
            instantiate_method_call,
            |(_, args)| args.to_vec(),
            seen,
            |this, (called, args), (_, _, caller_def_id)| {
                let instance = (called, args, caller_def_id);
                let mut reused = this.reused_generic_instances.borrow_mut();
                let is_new = !reused.contains(&instance);
                if is_new {
                    reused.push(instance);
                }
                is_new | this.record_reused_call(called, args, caller_def_id)
            },
        );
    }

    /// Checks, at each instance that uses a generic def's contract as instantiated, the bounds
    /// of std impls its analysis relied on at type parameters
    /// ([`Self::check_std_call_bounds`]). A bound still at a type parameter of the instance's
    /// caller is recorded for that caller in turn.
    fn check_reused_bound_impls(&mut self, seen: &mut HashSet<(mir_ty::TraitRef<'tcx>, DefId)>) {
        self.propagate_reused(
            |this| &this.spec_assumptions.assumed_bound_impls,
            |tcx, bound, args| mir_ty::EarlyBinder::bind(bound).instantiate(tcx, args),
            |bound| bound.args.to_vec(),
            seen,
            |this, bound, (_, _, caller_def_id)| {
                let typing_env = mir_ty::TypingEnv::post_analysis(this.tcx, caller_def_id);
                this.check_bound_impls(caller_def_id, typing_env, vec![bound])
            },
        );
    }

    /// Records that a body under `owner_fn_id` makes `coercion`, of which its type parameters do not
    /// say whether it makes a trait object. Returns whether it is new.
    pub fn record_open_unsize(&self, owner_fn_id: DefId, coercion: Unsize<'tcx>) -> bool {
        let root = self.tcx.typeck_root_def_id(owner_fn_id);
        let coercion = self.tcx.erase_regions(coercion);
        let mut open = self.spec_assumptions.open_unsizes.borrow_mut();
        let recorded = open.entry(root).or_default();
        if recorded.contains(&coercion) {
            return false;
        }
        recorded.push(coercion);
        true
    }

    /// Checks, at each instance that uses a generic def's contract as instantiated, that the unsize
    /// coercions its analysis left open ([`Self::record_open_unsize`]) make no trait object there:
    /// the body was not checked to make one, as `basic_block::Analyzer::unsize_to_dyn` checks a
    /// coercion to a type that names it. One still at a type parameter of the instance's caller is
    /// recorded for that caller in turn.
    fn check_reused_unsizes(&mut self, seen: &mut HashSet<(Unsize<'tcx>, DefId)>) {
        use mir_ty::TypeVisitableExt as _;

        self.propagate_reused(
            |this| &this.spec_assumptions.open_unsizes,
            |tcx, coercion, args| mir_ty::EarlyBinder::bind(coercion).instantiate(tcx, args),
            |(source_ty, ty)| vec![(*source_ty).into(), (*ty).into()],
            seen,
            |this, coercion, (def_id, generic_args, caller_def_id)| {
                let typing_env = mir_ty::TypingEnv::post_analysis(this.tcx, caller_def_id);
                let (source_ty, ty) = analyze::normalize(this.tcx, typing_env, coercion);
                let made = makes_trait_object(this.tcx, typing_env, source_ty, ty);
                if made == Some(false) {
                    return false;
                }
                if made.is_none() && (source_ty, ty).has_param() {
                    return this.record_open_unsize(caller_def_id, (source_ty, ty));
                }
                this.tcx.dcx().fatal(format!(
                    "`{}`, used in `{}`, makes a trait object by a coercion from `{source_ty}` to \
                     `{ty}`, which is not supported: a function with a contract is verified once, \
                     where its type parameters do not say that this is one",
                    this.tcx.def_path_str_with_args(def_id, generic_args),
                    this.tcx.def_path_str(caller_def_id),
                ));
            },
        );
    }

    /// Records that a body or contract analysed under `owner_fn_id` called the trait method
    /// `def_id`, which has no specification or one that leaves its postcondition to the impls
    /// ([`Self::trait_specs_leave_contract_to_impls`]), or named its `pre!`, at `generic_args` that
    /// name type parameters, and so took it to accept any arguments. Returns whether it is new.
    pub fn record_assumed_total_method(
        &self,
        owner_fn_id: DefId,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
    ) -> bool {
        let root = self.tcx.typeck_root_def_id(owner_fn_id);
        let call = (def_id, self.tcx.erase_regions(generic_args));
        let mut assumed = self.spec_assumptions.assumed_total_methods.borrow_mut();
        let recorded = assumed.entry(root).or_default();
        if recorded.contains(&call) {
            return false;
        }
        recorded.push(call);
        true
    }

    /// Checks, at each instance that uses a generic def's contract as instantiated, that every
    /// trait method its analysis called without a specification at a type parameter
    /// ([`Self::record_assumed_total_method`]) accepts any arguments there: the precondition of
    /// the impl the call resolves to holds of all of them. A call still at a type parameter of
    /// the instance's caller is assumed by that caller in turn, as
    /// [`Self::check_reused_spec_bounds`] does with spec bounds. An impl Thrust knows no contract
    /// of is not accepted, as a direct call to it is not, unless the trait has a spec, which then
    /// is the impl's and accepts any arguments.
    fn check_reused_total_methods(
        &mut self,
        seen: &mut HashSet<(MethodCall<'tcx>, DefId)>,
        checked: &mut HashSet<MethodCall<'tcx>>,
    ) {
        use mir_ty::TypeVisitableExt as _;

        self.propagate_reused(
            |this| &this.spec_assumptions.assumed_total_methods,
            instantiate_method_call,
            |(_, args)| args.to_vec(),
            seen,
            |this, (method, method_args), (reused, reused_args, caller_def_id)| {
                if method_args.has_param() {
                    return this.record_assumed_total_method(caller_def_id, method, method_args);
                }
                if checked.insert((method, method_args)) {
                    let reused = (reused, reused_args);
                    this.check_total_method(method, method_args, reused, caller_def_id);
                }
                false
            },
        );
    }

    /// Runs the checks at the instances that reuse a generic def's contract until none of them
    /// adds an instance or an assumption: an instance a check adds (resolving a contract read, or
    /// typing a total method) is checked in turn by all of them.
    pub fn check_reused_instances(&mut self) {
        if !self
            .spec_assumptions
            .unstated_spec_bounds
            .borrow()
            .is_empty()
        {
            self.tcx.dcx().abort_if_errors();
        }
        let mut contract_reads = HashSet::new();
        let mut bound_impls = HashSet::new();
        let mut unsizes = HashSet::new();
        let mut total_methods = HashSet::new();
        let mut checked_methods = HashSet::new();
        let mut spec_bounds = HashSet::new();
        let mut reused_calls = HashSet::new();
        let mut checked_at_model = 0;
        loop {
            let known = self.recorded_uses();
            self.check_contract_reads(&mut contract_reads);
            self.expand_reused_calls(&mut reused_calls);
            self.check_reused_at_other_model(&mut checked_at_model);
            self.check_reused_bound_impls(&mut bound_impls);
            self.check_reused_unsizes(&mut unsizes);
            self.check_reused_total_methods(&mut total_methods, &mut checked_methods);
            self.check_reused_spec_bounds(&mut spec_bounds);
            if self.recorded_uses() == known {
                return;
            }
        }
    }

    /// How many reused instances, and contract reads at concrete arguments, are recorded.
    fn recorded_uses(&self) -> (usize, usize) {
        let instances = self.reused_generic_instances.borrow().len();
        (instances, self.closed_contract_reads().len())
    }

    /// Runs `check` on each assumption that `recorded` keeps for the typeck root of a reused
    /// instance's def, or for the impl that has it, read at the instance's arguments by
    /// `instantiate`, with the instance, once per assumption and caller (`seen`), until no check
    /// reports that it recorded something and no instance is added. The assumptions a caller
    /// records for itself are checked at its own instances in turn. A def that reuses its own
    /// contract at a larger type (polymorphic recursion, `f::<T>` calling `f::<W<T>>`) would
    /// record its assumptions at ever larger types, so an assumption whose generic arguments
    /// (`type_args`) nest deeper than the crate's recursion limit stops the analysis, as rustc
    /// stops instantiating such a function.
    #[allow(clippy::too_many_arguments)]
    fn propagate_reused<T: Clone + Eq + std::hash::Hash>(
        &mut self,
        recorded: impl Fn(&Self) -> &RefCell<HashMap<DefId, Vec<T>>>,
        instantiate: impl Fn(TyCtxt<'tcx>, T, mir_ty::GenericArgsRef<'tcx>) -> T,
        type_args: impl Fn(&T) -> Vec<mir_ty::GenericArg<'tcx>>,
        seen: &mut HashSet<(T, DefId)>,
        mut check: impl FnMut(&mut Self, T, ReusedInstance<'tcx>) -> bool,
    ) {
        let mut seen_instances = 0;
        loop {
            let instances = self.reused_generic_instances.borrow().clone();
            let mut grew = instances.len() != seen_instances;
            seen_instances = instances.len();
            for instance in instances {
                let (def_id, generic_args, caller_def_id) = instance;
                let root = self.tcx.typeck_root_def_id(def_id);
                // The laws an impl inherits are proved under the impl itself.
                let assumed: Vec<T> = std::iter::once(root)
                    .chain(self.tcx.impl_of_assoc(root))
                    .filter_map(|owner| recorded(self).borrow().get(&owner).cloned())
                    .flatten()
                    .collect();
                for assumption in assumed {
                    let assumption = instantiate(self.tcx, assumption, generic_args);
                    let limit = self.tcx.recursion_limit().0;
                    if type_args(&assumption).into_iter().map(type_depth).max() > Some(limit) {
                        self.tcx.dcx().fatal(format!(
                            "`{}` reuses its contract at types nested deeper than the recursion \
                             limit ({limit}), as a polymorphically recursive function does, which \
                             is not supported",
                            self.tcx.def_path_str(def_id),
                        ));
                    }
                    if seen.insert((assumption.clone(), caller_def_id)) {
                        grew |= check(self, assumption, instance);
                    }
                }
            }
            if !grew {
                return;
            }
        }
    }

    fn check_total_method(
        &mut self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        (reused, reused_args): MethodCall<'tcx>,
        caller_def_id: DefId,
    ) {
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let Ok(Some(instance)) =
            mir_ty::Instance::try_resolve(self.tcx, typing_env, def_id, generic_args)
        else {
            self.tcx.dcx().fatal(format!(
                "`{}` uses the contract of `{}`, whose body was analyzed assuming that `{}` \
                 accepts any arguments, and its code cannot be resolved to be checked",
                self.tcx.def_path_str(caller_def_id),
                self.tcx.def_path_str_with_args(reused, reused_args),
                self.tcx.def_path_str_with_args(def_id, generic_args),
            ));
        };
        let trait_spec_accepts_all = self.trait_specs_leave_contract_to_impls(def_id);
        if matches!(instance.def, mir_ty::InstanceKind::Virtual(..)) && !trait_spec_accepts_all {
            self.tcx.dcx().fatal(format!(
                "`{}` uses the contract of `{}`, whose body was analyzed over its type parameters \
                 assuming that `{}`, which has no contract on the trait, accepts any arguments; \
                 at the trait object `{}` this cannot be checked of the impls it stands for, \
                 which is not supported",
                self.tcx.def_path_str(caller_def_id),
                self.tcx.def_path_str_with_args(reused, reused_args),
                self.tcx.def_path_str(def_id),
                generic_args.type_at(0),
            ));
        }
        let Some(def_ty) = self.def_ty_with_args(instance.def_id(), instance.args, caller_def_id)
        else {
            if trait_spec_accepts_all {
                return;
            }
            self.tcx.dcx().fatal(format!(
                "`{}` uses the contract of `{}`, whose body was analyzed assuming that `{}` \
                 accepts any arguments; `{instance}`, which runs there, has no specification to \
                 check that",
                self.tcx.def_path_str(caller_def_id),
                self.tcx.def_path_str_with_args(reused, reused_args),
                self.tcx.def_path_str(def_id),
            ));
        };
        self.check_accepts_all(&def_ty, instance);
        // `pre!` reads there the trait's contract, when it covers the instance only.
        if self.takes_narrower_trait_spec(instance.def_id(), instance.args, caller_def_id) {
            if let Some(spec_ty) = self.def_ty_with_args(def_id, generic_args, caller_def_id) {
                self.check_accepts_all(&spec_ty, instance);
            }
        }
    }

    /// Checks that the precondition of `ty`, a contract of `instance`, holds of any arguments.
    fn check_accepts_all(&mut self, ty: &rty::RefinedType, instance: mir_ty::Instance<'tcx>) {
        let fn_ty = ty.ty.as_function().expect("a method has a function type");
        let mut builder = chc::ClauseBuilder::default();
        let args: IndexVec<rty::FunctionParamIdx, _> = fn_ty
            .params
            .iter()
            .map(|param| chc::Term::var(builder.add_var(param.ty.to_sort())))
            .collect();
        let mut pre = chc::Body::top();
        for (idx, param) in fn_ty.params.iter_enumerated() {
            assert!(param.refinement.existentials.is_empty());
            pre.push_conj(param.refinement.body.clone().subst_var(|v| match v {
                rty::RefinedTypeVar::Value => args[idx].clone(),
                rty::RefinedTypeVar::Free(j) => args[j].clone(),
                rty::RefinedTypeVar::Existential(_) => unreachable!(),
            }));
        }
        let origin = chc::debug::origin::Entry::described(format!(
            "precondition of {instance} at any arguments, assumed by a generic analysis"
        ));
        let clauses = builder.head(pre, origin);
        self.extend_clauses(clauses);
    }
}
