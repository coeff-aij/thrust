//! The impls rustc's built-in derives generate.
//!
//! The Rust Reference fixes what each built-in derive generates, so a method of such an impl
//! is not analyzed when that semantics implies the contract std.rs gives the trait method:
//!
//! - `PartialEq::eq` compares the fields with `==`, and `Clone::clone` clones each field, so
//!   they are `result == (*x == *y)` and `result == *x` when the type's model is the tuple (or
//!   datatype) of its fields' models, or the model of its one field besides `PhantomData`s. They
//!   are also when the model has that form and states more than the types of the fields do, such as
//!   the range of a `u64` for an `i64`, as the body then may not use the fields: the methods read
//!   the values of existing structs, and a clone is equal to `*x`, which has what the model
//!   states. For `eq`, `==` on the type must also be equality of models, as
//!   std.rs's `ModelEq` decides it (`PartialEq` is not derivable for a type holding a `Ghost`,
//!   which has none). A clone acts on the model of every type, as std.rs's spec states; an impl
//!   written for a field's type is checked against that spec.
//! - `Hash::hash` and `Default::default` call the same method of each field, whose contracts (no
//!   panic, nothing more) they then have. An impl of the crate is checked to have it at the
//!   field's type, that of `hash` at each hasher the crate is found to run it with. Not checked are
//!   a `hash` run at type parameters of a generic function that nothing in the crate calls (#844),
//!   and the methods of a generic hasher of the crate at the type arguments `hash` runs them at
//!   (#845). The result of `default` is also taken to have what the type's model states of every
//!   value, such as the range of a `u64`, which the value its fields build must have
//!   ([`gives_its_model`]).
//! - `Eq::assert_receiver_is_total_eq` only names `AssertParamIsEq<F>` of each field type `F` in
//!   a `let _:`, a check at type-checking time; its body does nothing at run time, so it has
//!   std.rs's contract (no panic, nothing more).
//! - `PartialOrd::partial_cmp` and `Ord::cmp` compare the fields lexicographically in declaration
//!   order, and a fieldless enum by its discriminants. A type with such a derive and no
//!   `PartialOrdSpec` impl is given that order as its `compares` relation ([`Compares`]), from
//!   the relations of its fields, and the two methods have std.rs's contracts over it.
//! - `Debug::fmt` writes to a `Formatter`, which has no model; it is taken as
//!   `#[thrust::unreachable]`.

use rustc_middle::ty::{self as mir_ty, TyCtxt, TypeVisitableExt as _};
use rustc_span::def_id::DefId;
use rustc_span::{sym, Symbol};

use crate::analyze::{self, model_eq, DefIdCache};
use crate::chc;
use crate::refine::{self, TypeBuilder};
use crate::rty;

/// The trait, by its diagnostic name, whose built-in derive generated the impl that `def_id` is a
/// method of.
pub fn derived_trait(tcx: TyCtxt<'_>, def_id: DefId) -> Option<Symbol> {
    let impl_did = tcx.impl_of_assoc(def_id)?;
    let is_derived = tcx.is_builtin_derived(impl_did);
    let trait_did = tcx.trait_id_of_impl(impl_did).filter(|_| is_derived)?;
    tcx.get_diagnostic_name(trait_did)
}

/// Whether `def_id` is a method of an impl one of rustc's built-in derives generated whose body
/// is not analyzed: it has the contract of the trait method.
pub fn is_trusted<'tcx>(
    analyzer: &analyze::Analyzer<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    def_id: DefId,
) -> bool {
    let (tcx, def_ids) = (analyzer.tcx(), &analyzer.def_ids());
    let Some(derived_trait) = derived_trait(tcx, def_id) else {
        return false;
    };
    let self_ty = tcx.type_of(tcx.parent(def_id)).instantiate_identity();
    let has_fields_model = || {
        has_structural_model(type_builder, self_ty)
            || has_transparent_model(tcx, def_ids, type_builder, self_ty)
            || type_builder.is_model_narrower_than_fields(self_ty)
    };
    match derived_trait {
        sym::Hash | sym::Eq => true,
        sym::Default => gives_its_model(analyzer, type_builder, self_ty, def_id),
        sym::PartialEq => {
            // Without std.rs's `Model` (THRUST_NO_INJECT_STD) nothing says the fields' `==` is
            // model equality, so the derive is analyzed.
            has_fields_model()
                && def_ids.model_ty().is_some_and(|model_ty| {
                    !matches!(
                        model_eq::model_eq(tcx, tcx.parent(model_ty), self_ty),
                        model_eq::SpecBound::Fails
                    )
                })
        }
        sym::Clone => has_fields_model(),
        sym::PartialOrd | sym::Ord => has_generated_compares(tcx, def_ids, type_builder, self_ty),
        _ => false,
    }
}

/// The bounds a trusted derived method `def_id` relies on: its trait at each field's type, whose
/// method the derive calls on the field (`Clone::clone` of each field for `#[derive(Clone)]`).
pub fn field_bounds<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<mir_ty::TraitRef<'tcx>> {
    let Some(impl_did) = tcx.impl_of_assoc(def_id) else {
        return Vec::new();
    };
    let Some(trait_ref) = tcx.impl_trait_ref(impl_did) else {
        return Vec::new();
    };
    let trait_ref = trait_ref.instantiate_identity();
    let self_ty = trait_ref.self_ty();
    field_tys(tcx, self_ty)
        .into_iter()
        .map(|field_ty| {
            let args = trait_ref.args.iter().map(|arg| match arg.as_type() {
                Some(ty) if ty == self_ty => field_ty.into(),
                _ => arg,
            });
            mir_ty::TraitRef::new(tcx, trait_ref.def_id, args)
        })
        .collect()
}

/// Whether the ADT `ty` has the built-in derive of `Default`.
pub fn derives_default<'tcx>(tcx: TyCtxt<'tcx>, ty: mir_ty::Ty<'tcx>) -> bool {
    let default_trait = tcx.get_diagnostic_item(sym::Default);
    let mut impls = default_trait
        .into_iter()
        .flat_map(|default_trait| tcx.non_blanket_impls_for_ty(default_trait, ty));
    impls.any(|impl_did| tcx.is_builtin_derived(impl_did))
}

/// Whether `clone` of `ty` copies the bits of the value, so that the clone is the original in
/// whatever a model may depend on. That of a `Vec` does not: it may have another capacity, which
/// the model of a `Vec` leaves out.
pub fn clone_copies<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    if ty.is_trivially_pure_clone_copy() || is_phantom_data(tcx, ty) {
        return true;
    }
    let parts = match ty.kind() {
        mir_ty::TyKind::Tuple(tys) => tys.to_vec(),
        mir_ty::TyKind::Array(elem, _) => vec![*elem],
        mir_ty::TyKind::Adt(adt, args) if has_derived_clone(tcx, typing_env, ty) => {
            analyze::adt_field_tys(tcx, typing_env, *adt, args)
        }
        _ => return false,
    };
    let mut parts = parts.into_iter();
    parts.all(|part| clone_copies(tcx, typing_env, part))
}

/// Whether the `clone` that runs for a value of `ty` is that of the built-in derive. The ADT may
/// have another impl of `Clone`, written by hand for other type arguments.
fn has_derived_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    let clone = tcx.lang_items().clone_fn().and_then(|clone| {
        analyze::resolved_callee(tcx, typing_env, clone, tcx.mk_args(&[ty.into()]))
    });
    clone.is_some_and(|clone| derived_trait(tcx, clone.def_id()) == Some(sym::Clone))
}

/// Whether `def_id` is the `fmt` of an impl rustc's built-in `Debug` derive generated, which is
/// taken as `#[thrust::unreachable]`.
pub fn is_debug_fmt(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    derived_trait(tcx, def_id) == Some(sym::Debug)
}

/// Whether `clause` is `ty: PartialOrdSpec` for a `ty` whose `compares` is generated.
pub fn holds_by_generated_compares<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_ids: &DefIdCache<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    clause: mir_ty::Clause<'tcx>,
) -> bool {
    clause.as_trait_clause().is_some_and(|pred| {
        let trait_ref = pred.skip_binder().trait_ref;
        Some(trait_ref.def_id) == def_ids.partial_ord_spec()
            && has_generated_compares(tcx, def_ids, type_builder, trait_ref.self_ty())
    })
}

/// Whether `ty` takes its `PartialOrdSpec::compares` from its derived `PartialOrd`: `ty` is a
/// struct whose fields each have a `compares` (or are `PhantomData`), or a fieldless enum; its
/// `PartialOrd` impl is the built-in derive; its model is structural; and it has no
/// `PartialOrdSpec` impl of its own.
pub fn has_generated_compares<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_ids: &DefIdCache<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    let Some(spec_trait) = def_ids.partial_ord_spec() else {
        return false;
    };
    let mir_ty::TyKind::Adt(adt, _) = ty.kind() else {
        return false;
    };
    if ty.has_param()
        || implements(tcx, spec_trait, ty)
        || !has_derived_partial_ord(tcx, ty)
        || !has_structural_model(type_builder, ty)
    {
        return false;
    }
    if adt.is_enum() {
        return !adt.variants().is_empty() && adt.all_fields().next().is_none();
    }
    field_tys(tcx, ty).into_iter().all(|field_ty| {
        is_phantom_data(tcx, field_ty)
            || implements(tcx, spec_trait, field_ty)
            || has_generated_compares(tcx, def_ids, type_builder, field_ty)
    })
}

/// Whether the `PartialOrd` impl of `ty` is the built-in derive.
fn has_derived_partial_ord<'tcx>(tcx: TyCtxt<'tcx>, ty: mir_ty::Ty<'tcx>) -> bool {
    let Some(partial_cmp) = tcx.get_diagnostic_item(sym::cmp_partialord_cmp) else {
        return false;
    };
    let args = tcx.mk_args(&[ty.into(), ty.into()]);
    let typing_env = mir_ty::TypingEnv::fully_monomorphized();
    let Ok(Some(instance)) = mir_ty::Instance::try_resolve(tcx, typing_env, partial_cmp, args)
    else {
        return false;
    };
    tcx.impl_of_assoc(instance.def_id())
        .is_some_and(|impl_did| tcx.is_builtin_derived(impl_did))
}

fn implements<'tcx>(tcx: TyCtxt<'tcx>, trait_did: DefId, ty: mir_ty::Ty<'tcx>) -> bool {
    use rustc_infer::infer::TyCtxtInferExt as _;
    use rustc_trait_selection::infer::InferCtxtExt as _;

    let (infcx, param_env) = tcx
        .infer_ctxt()
        .build_with_typing_env(mir_ty::TypingEnv::fully_monomorphized());
    infcx
        .type_implements_trait(trait_did, [ty], param_env)
        .must_apply_modulo_regions()
}

/// Whether the model of the ADT `ty` is the same ADT (at its arguments' models): the tuple of its
/// fields' models for a struct, the datatype of them for an enum. A type without a `Model` impl
/// has that model.
fn has_structural_model<'tcx>(type_builder: &TypeBuilder<'tcx>, ty: mir_ty::Ty<'tcx>) -> bool {
    let model = type_builder.resolve_model_ty(ty);
    model.ty_adt_def().is_some() && model.ty_adt_def() == ty.ty_adt_def()
}

/// Whether the model of the struct `ty` is the model of one of its fields, the others being
/// `PhantomData`.
fn has_transparent_model<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_ids: &DefIdCache<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    if !ty.ty_adt_def().is_some_and(|adt| adt.is_struct()) {
        return false;
    }
    let live: Vec<_> = field_tys(tcx, ty)
        .into_iter()
        .filter(|field_ty| !is_phantom_data(tcx, *field_ty))
        .collect();
    let [field_ty] = live[..] else {
        return false;
    };
    model_of(def_ids, type_builder, field_ty) == model_of(def_ids, type_builder, ty)
}

/// Whether the derived `Default::default` `def_id` of the ADT `ty` gives what the `Model` of `ty`
/// states of every value: whether the value its fields build does ([`rty::has_facts_of`]). When it
/// does not, the body is to be checked, which stops here if it cannot be, as the fields build no
/// value of the model. What depends on a type or const parameter in `ty`, such as whether they do,
/// is asked at each instance ([`analyze::Analyzer::has_other_model_at_instance`]).
pub fn gives_its_model<'tcx>(
    analyzer: &analyze::Analyzer<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    ty: mir_ty::Ty<'tcx>,
    def_id: DefId,
) -> bool {
    if type_builder.resolve_model_ty(ty) == ty {
        return true;
    }
    // No verified code has a value of a type that the logic has none for.
    let Some(model) = type_builder.build_if_supported(ty) else {
        return true;
    };
    // A value with a field of such a type has no form that verified code can build.
    let from_fields = type_builder.type_from_fields(ty);
    let from_fields = from_fields.unwrap_or(rty::Type::opaque());
    if analyzer.meets_model(&from_fields, ty, &model, type_builder) {
        return true;
    }
    if from_fields.to_sort() == model.to_sort() {
        return false;
    }
    if ty.has_non_region_param() {
        return true;
    }
    let tcx = analyzer.tcx();
    let impl_did = tcx.parent(def_id);
    let impl_ty = tcx.type_of(impl_did).instantiate_identity();
    tcx.dcx()
        .struct_span_fatal(
            tcx.def_span(impl_did),
            format!(
                "the `Model` of `{ty}` states the range of an integer, a `char` or the length of an \
                 array and has another form than the fields, so the derived `Default` cannot be \
                 checked to give it"
            ),
        )
        .with_help(format!(
            "leave that out of the `Model`, such as `Int` for `usize`, or write `impl Default for \
             {impl_ty}` with a contract and `#[thrust::trusted]`"
        ))
        .emit()
}

/// The model of `ty`, with a `<X as Model>::Ty` left unresolved taken as the model of `X`, as
/// [`TypeBuilder::build`] takes it (the model of a type parameter is the parameter).
fn model_of<'tcx>(
    def_ids: &DefIdCache<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> mir_ty::Ty<'tcx> {
    let model = type_builder.resolve_model_ty(ty);
    match model.kind() {
        mir_ty::TyKind::Alias(mir_ty::AliasTyKind::Projection, alias)
            if Some(alias.def_id) == def_ids.model_ty() =>
        {
            type_builder.resolve_model_ty(alias.self_ty())
        }
        _ => model,
    }
}

/// The types of the fields of every variant of the ADT `ty`.
fn field_tys<'tcx>(tcx: TyCtxt<'tcx>, ty: mir_ty::Ty<'tcx>) -> Vec<mir_ty::Ty<'tcx>> {
    let mir_ty::TyKind::Adt(adt, args) = ty.kind() else {
        return Vec::new();
    };
    adt.all_fields().map(|field| field.ty(tcx, args)).collect()
}

fn is_phantom_data(tcx: TyCtxt<'_>, ty: mir_ty::Ty<'_>) -> bool {
    ty.ty_adt_def().map(|adt| adt.did()) == tcx.lang_items().phantom_data()
}

/// The generated `compares` relation of a type for which [`has_generated_compares`] holds,
/// as a formula. A field's relation is its type's `compares` predicate, or its own generated
/// relation; a `PhantomData` field compares equal.
pub struct Compares<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    analyzer: &'a analyze::Analyzer<'tcx>,
    type_builder: &'a TypeBuilder<'tcx>,
    /// `PartialOrdSpec::compares`
    compares: DefId,
}

impl<'a, 'tcx> Compares<'a, 'tcx> {
    pub fn new(
        analyzer: &'a analyze::Analyzer<'tcx>,
        type_builder: &'a TypeBuilder<'tcx>,
        compares: DefId,
    ) -> Self {
        Self {
            tcx: analyzer.tcx(),
            analyzer,
            type_builder,
            compares,
        }
    }

    /// `ty::compares(x, y, ord)`: for a struct, the first field whose relation does not hold at
    /// `Some(Equal)` decides `ord`, as the derived `partial_cmp` returns the first field's result
    /// that is not `Some(Equal)`; for a fieldless enum, the order of the discriminants.
    pub fn formula<V>(
        &self,
        ty: mir_ty::Ty<'tcx>,
        x: chc::Term<V>,
        y: chc::Term<V>,
        ord: chc::Term<V>,
    ) -> chc::Formula<V>
    where
        V: Clone,
    {
        let adt = ty.ty_adt_def().expect("a generated compares is of an ADT");
        if adt.is_enum() {
            let d_sym = refine::datatype_symbol(self.tcx, adt.did());
            return self.int_compares(
                chc::Term::datatype_discr(d_sym.clone(), x),
                chc::Term::datatype_discr(d_sym, y),
                ord,
            );
        }
        let fields = field_tys(self.tcx, ty);
        let Some((last, init)) = fields.split_last() else {
            return chc::Formula::Atom(ord.equal_to(self.ordering("Equal")));
        };
        let field = |idx: usize, ty, ord| {
            self.field_formula(
                ty,
                x.clone().tuple_proj(idx),
                y.clone().tuple_proj(idx),
                ord,
            )
        };
        let mut formula = field(init.len(), *last, ord.clone());
        for (idx, ty) in init.iter().enumerate().rev() {
            let equal = field(idx, *ty, self.ordering("Equal"));
            let decided = field(idx, *ty, ord.clone());
            formula = equal.clone().and(formula).or(equal.not().and(decided));
        }
        formula
    }

    fn field_formula<V>(
        &self,
        ty: mir_ty::Ty<'tcx>,
        x: chc::Term<V>,
        y: chc::Term<V>,
        ord: chc::Term<V>,
    ) -> chc::Formula<V>
    where
        V: Clone,
    {
        if is_phantom_data(self.tcx, ty) {
            return chc::Formula::Atom(ord.equal_to(self.ordering("Equal")));
        }
        if has_generated_compares(self.tcx, &self.analyzer.def_ids(), self.type_builder, ty) {
            return self.formula(ty, x, y, ord);
        }
        let instance = mir_ty::Instance::try_resolve(
            self.tcx,
            mir_ty::TypingEnv::fully_monomorphized(),
            self.compares,
            self.tcx.mk_args(&[ty.into()]),
        )
        .unwrap()
        .expect("a field of a type with a generated compares implements PartialOrdSpec");
        let pred = self.analyzer.predicate_with_args(
            instance.def_id(),
            instance.args,
            self.type_builder.owner_fn_id(),
        );
        chc::Formula::Atom(chc::Atom::new(pred.into(), vec![x, y, ord]))
    }

    /// The `compares` of the integers in std.rs.
    fn int_compares<V>(
        &self,
        x: chc::Term<V>,
        y: chc::Term<V>,
        ord: chc::Term<V>,
    ) -> chc::Formula<V>
    where
        V: Clone,
    {
        let case = |pred: chc::KnownPred, variant| {
            chc::Formula::Atom(chc::Atom::new(pred.into(), vec![x.clone(), y.clone()])).and(
                chc::Formula::Atom(ord.clone().equal_to(self.ordering(variant))),
            )
        };
        case(chc::KnownPred::LESS_THAN, "Less")
            .or(case(chc::KnownPred::EQUAL, "Equal"))
            .or(case(chc::KnownPred::GREATER_THAN, "Greater"))
    }

    /// `Some(Ordering::<variant>)`.
    fn ordering<V>(&self, variant: &str) -> chc::Term<V> {
        let lang_items = self.tcx.lang_items();
        let ordering_did = lang_items.ordering_enum().unwrap();
        let option_did = lang_items.option_type().unwrap();
        let ordering_ty = self.tcx.type_of(ordering_did).instantiate_identity();
        let ordering = self.ctor(ordering_did, variant, Vec::new(), Vec::new());
        let ordering_sort = self.type_builder.build(ordering_ty).to_sort();
        self.ctor(option_did, "Some", vec![ordering_sort], vec![ordering])
    }

    fn ctor<V>(
        &self,
        adt_did: DefId,
        variant: &str,
        sort_args: Vec<chc::Sort>,
        fields: Vec<chc::Term<V>>,
    ) -> chc::Term<V> {
        let d_sym = refine::datatype_symbol(self.tcx, adt_did);
        let v_sym = refine::variant_symbol(&d_sym, variant);
        chc::Term::datatype_ctor(d_sym, sort_args, v_sym, fields)
    }
}
