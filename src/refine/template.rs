use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use num_bigint::BigInt;
use rustc_abi::FieldIdx;
use rustc_hir::def::DefKind;
use rustc_index::IndexVec;
use rustc_middle::mir::{Local, Mutability};
use rustc_middle::ty as mir_ty;
use rustc_span::def_id::{DefId, LocalDefId};

use super::basic_block::BasicBlockType;
use crate::analyze::{self, DefIdCache, EnumDefs, Reach, TypeParam, TypeParamMap};
use crate::chc;
use crate::refine;
use crate::rty;

/// The model of a contiguous sequence of `elem_ty`: the native sequence that `thrust_models`
/// gives to `Vec<T>`, `[T]` and `[T; N]` alike. The type of `[T; N]` also fixes the length
/// ([`array_model_type`]).
///
/// A concrete element type never needs this: `<Vec<i64> as Model>::Ty` normalizes to
/// `model::Seq<model::Int>`, which `model_adt` maps to the same type. A generic element type
/// does not get that far: where it is not bounded by `Model` the projection does not normalize,
/// and where it is, the nested alias it leaves behind makes `resolve_model_ty` discard the
/// normalization. The element's model is then the element type as `build` sees it, a type
/// parameter, and the sequence over it is spelled out here.
fn seq_model_type<V>(elem_ty: rty::Type<V>) -> rty::Type<V> {
    rty::Type::Seq {
        elem: Box::new(rty::RefinedType::unrefined(elem_ty)),
        fixed_len: None,
    }
}

/// The model of an array `[T; len]` of `elem_ty`: the sequence of [`seq_model_type`] whose values
/// all have the length `len`, as Creusot's type invariant of `[T; N]` states; `len` is `None` for
/// a length that is a generic parameter.
pub fn array_model_type<V>(elem_ty: rty::Type<V>, len: Option<rty::ArrayLen>) -> rty::Type<V> {
    rty::Type::Seq {
        elem: Box::new(rty::RefinedType::unrefined(elem_ty)),
        fixed_len: len,
    }
}

/// The model of an iterator over a contiguous sequence: the `(base, cursor)` pair, where the
/// cursor is the position of the element the next `next` will return and the base is the whole
/// sequence the iterator was made from.
///
/// Spelling the pair out here is what lets the element type be a type parameter, the same way
/// `seq_model_type` does for the sequence types themselves. Unlike those, though, the struct
/// traversal is not merely unhelpful for these three but impossible: every one of them reaches
/// a `*const T` through `NonNull`, which has no model at any element type at all.
fn seq_iter_model_type<V>(base_ty: rty::Type<V>) -> rty::Type<V> {
    rty::TupleType::new(vec![
        rty::PointerType::own(base_ty).into(),
        rty::PointerType::own(rty::Type::int()).into(),
    ])
    .into()
}

/// The model of `slice::IterMut`: the two halves of the `&mut [T]` it was made from, as
/// separate sequences, and the cursor.
///
/// The two halves are named rather than carried as one `Mut`, because a `Mut` here would not
/// be a borrow of the iterator's own. The drop rule resolves every `Mut` it finds while
/// walking a dying local's model, which is right for a borrow that ends there and wrong for a
/// second name of a pair the caller still holds: the iterator freezes its base, so the pair's
/// current half stops following the writes, and resolving it would equate what the caller
/// passed in with what the writes produced. `iter_mut` relates the two sequences to the
/// reference itself, and states the length preservation that the drop rule used to supply.
fn mut_seq_iter_model_type<V: Clone>(seq_ty: rty::Type<V>) -> rty::Type<V> {
    rty::TupleType::new(vec![
        rty::PointerType::own(seq_ty.clone()).into(),
        rty::PointerType::own(seq_ty).into(),
        rty::PointerType::own(rty::Type::int()).into(),
    ])
    .into()
}

/// Whether every value of `ty` is one of `model`: they have the same sort, and the facts that
/// `model` has are facts of `ty`.
fn holds(model: &rty::Type<rty::Closed>, ty: &rty::Type<rty::Closed>) -> bool {
    model.to_sort() == ty.to_sort() && rty::has_facts_of(ty, model, None)
}

/// The element type of one of the three sequence iterators.
///
/// It is the first type argument, but not the first argument: `slice::Iter` and
/// `slice::IterMut` take a lifetime ahead of it and `vec::IntoIter` an allocator behind it.
fn iterated_elem_ty<'tcx>(
    ty: mir_ty::Ty<'tcx>,
    args: &'tcx mir_ty::List<mir_ty::GenericArg<'tcx>>,
) -> mir_ty::Ty<'tcx> {
    args.types()
        .next()
        .unwrap_or_else(|| panic!("sequence iterator without an element type: {ty:?}"))
}

pub trait TemplateRegistry {
    fn register_template<V: chc::Var>(&mut self, tmpl: rty::Template<V>) -> rty::RefinedType<V>;
}

impl<T> TemplateRegistry for &mut T
where
    T: TemplateRegistry + ?Sized,
{
    fn register_template<V: chc::Var>(&mut self, tmpl: rty::Template<V>) -> rty::RefinedType<V> {
        T::register_template(self, tmpl)
    }
}

/// [`TemplateScope`] with no variables in scope.
#[derive(Clone, Default)]
pub struct EmptyTemplateScope;

impl TemplateScope for EmptyTemplateScope {
    type Var = rty::Closed;
    fn build_template(&self) -> rty::TemplateBuilder<Self::Var> {
        rty::TemplateBuilder::default()
    }
}

pub trait TemplateScope {
    type Var: chc::Var;
    fn build_template(&self) -> rty::TemplateBuilder<Self::Var>;
}

impl<T> TemplateScope for &T
where
    T: TemplateScope,
{
    type Var = T::Var;
    fn build_template(&self) -> rty::TemplateBuilder<Self::Var> {
        T::build_template(self)
    }
}

impl<T> TemplateScope for rty::TemplateBuilder<T>
where
    T: chc::Var,
{
    type Var = T;
    fn build_template(&self) -> rty::TemplateBuilder<T> {
        self.clone()
    }
}

/// Translates [`mir_ty::Ty`] to [`rty::RefinedType`].
///
/// This struct implements a translation from Rust MIR types to Thrust types.
/// Thrust types may contain refinement predicates which do not exist in MIR types, and
/// [`TypeBuilder::build`] leaves them unrefined. An unsigned integer becomes [`rty::Type::UInt`]
/// with its width, whose values are in range by the type itself. This also provides
/// [`TypeBuilder::for_template`] to build refinement types by filling unknown predicates with
/// templates with predicate variables.
#[derive(Clone)]
pub struct TypeBuilder<'tcx> {
    tcx: mir_ty::TyCtxt<'tcx>,
    def_ids: DefIdCache<'tcx>,
    owner_fn_id: DefId,
    typing_env: mir_ty::TypingEnv<'tcx>,
    /// Maps index in [`mir_ty::ParamTy`] to [`rty::TypeParamIdx`].
    /// These indices may differ because we skip lifetime parameters and they always need to be
    /// mapped when we translate a [`mir_ty::ParamTy`] to [`rty::ParamType`].
    /// See [`rty::TypeParamIdx`] for more details.
    param_idx_mapping: HashMap<u32, rty::TypeParamIdx>,
    type_params: Rc<RefCell<TypeParamMap<'tcx>>>,
    system: Rc<RefCell<chc::System>>,
    enum_defs: Rc<RefCell<EnumDefs>>,
    /// The structs whose fields are being built, outermost first.
    structs_in_progress: Rc<RefCell<Vec<mir_ty::Ty<'tcx>>>>,
    /// Whether a type parameter and a projection of one are built as `!`
    /// ([`Self::erasing_params`]).
    erases_params: bool,
    length_vars: LengthVars<'tcx>,
    /// In a builder that keeps them ([`Self::with_unknown_lengths`]), the lengths of arrays without a
    /// value here in the types built so far, each with the variable that stands for it.
    unknown_lengths: Option<Rc<RefCell<UnknownLengths<'tcx>>>>,
    /// Set in the builder of [`ArrayLengthTypes`].
    kept_lengths: Option<Rc<RefCell<KeptLengths<'tcx>>>>,
}

/// The variables that stand for the lengths of arrays without a value in a function, one for each, so
/// that two types built for the function are equal when their arrays have the same lengths.
pub type LengthVars<'tcx> =
    Rc<RefCell<HashMap<(DefId, mir_ty::Const<'tcx>), chc::UserQuantifiedVarId>>>;

type UnknownLengths<'tcx> = Vec<(mir_ty::Const<'tcx>, chc::UserQuantifiedVarId)>;

/// What the building of types with the lengths of all their arrays collects.
#[derive(Default)]
struct KeptLengths<'tcx> {
    /// Whether only the lengths that a value of a run is known to have are kept
    /// ([`ArrayLengthTypes::of_run_values`]).
    of_run_values: bool,
    /// Whether an array was met in the type built last.
    met_array: bool,
    payloads: rty::EnumPayloads,
    /// The enums whose payloads were built or are being built.
    enums: HashSet<mir_ty::Ty<'tcx>>,
    /// Those that enclose this position, by the size of their type, outermost first.
    enclosing_sizes: Vec<usize>,
}

/// Builds types that keep the length of every array in them ([`rty::Type::Seq`]).
///
/// [`TypeBuilder::build`] keeps it only of an array, one in its elements, and one a reference or a
/// box points to: any other type is replaced by its model, normalized, where an array is a
/// sequence already. Here a type at this instance is one of
///
/// - an array, whose length is kept;
/// - a projection: `<X as Model>::Ty` is built as `X`, and any other is normalized. One that does
///   not normalize belongs to a type parameter, of which nothing more is known here;
/// - any other type: the model that its impl of `Model` writes, at the impl's arguments, or its
///   fields where the model is the type itself.
///
/// The parts of the last are such types again, so every array that the model of a type can contain
/// at this instance is met.
pub struct ArrayLengthTypes<'tcx> {
    model: TypeBuilder<'tcx>,
    with_lengths: TypeBuilder<'tcx>,
    kept: Rc<RefCell<KeptLengths<'tcx>>>,
}

impl<'tcx> ArrayLengthTypes<'tcx> {
    pub fn new(builder: &TypeBuilder<'tcx>) -> Self {
        Self::keeping(builder, KeptLengths::default())
    }

    /// As [`Self::new`], for the lengths that a value of a run is known to have. A ghost made where
    /// `X` is a type parameter is not checked to have those of an array that stands for it, and
    /// nothing relates a value of a type to the model of another type that a crate writes for it
    /// (`type Ty = <[X; N] as Model>::Ty`): such a type is built as its model, normalized.
    pub fn of_run_values(builder: &TypeBuilder<'tcx>) -> Self {
        let kept = KeptLengths {
            of_run_values: true,
            ..Default::default()
        };
        Self::keeping(builder, kept)
    }

    fn keeping(builder: &TypeBuilder<'tcx>, kept: KeptLengths<'tcx>) -> Self {
        let kept = Rc::new(RefCell::new(kept));
        let mut with_lengths = builder.with_unknown_lengths();
        with_lengths.kept_lengths = Some(Rc::clone(&kept));
        ArrayLengthTypes {
            model: builder.clone(),
            with_lengths,
            kept,
        }
    }

    /// The type of the values of `ty`. `None` when a model on the way has another sort at an array
    /// than at the array's model.
    pub fn build(&self, ty: mir_ty::Ty<'tcx>) -> Option<rty::Type<rty::Closed>> {
        // A `<X as Model>::Ty` written in `ty` is the type it normalizes to.
        self.build_unnormalized(analyze::normalize(
            self.model.tcx,
            self.model.typing_env,
            ty,
        ))
    }

    /// [`Self::build`] of `written`, a type over type parameters, where they stand for `args`. A
    /// `<T as Model>::Ty` written there is built as the type that stands for `T`: a proof over `T`
    /// takes a value of it for the model of a value of `T`, which has the lengths of that type.
    pub fn build_at(
        &self,
        written: mir_ty::Ty<'tcx>,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> Option<rty::Type<rty::Closed>> {
        let tcx = self.model.tcx;
        let ty = mir_ty::EarlyBinder::bind(written).instantiate(tcx, args);
        self.build_unnormalized(tcx.erase_regions(ty))
    }

    fn build_unnormalized(&self, ty: mir_ty::Ty<'tcx>) -> Option<rty::Type<rty::Closed>> {
        self.kept.borrow_mut().met_array = false;
        let sort = self.model.build_ty(ty).to_sort();
        let of_sort = |ty| Some(self.with_lengths.build_ty(ty)).filter(|ty| ty.to_sort() == sort);
        of_sort(ty).or_else(|| {
            // A type whose model has another sort than the type, as a trait object: the facts are
            // those of the model.
            if self.kept.borrow().met_array {
                return None;
            }
            of_sort(self.model.resolve_model_ty(ty))
        })
    }

    /// The lengths without a value here in the types built so far
    /// ([`TypeBuilder::unknown_lengths`]).
    pub fn unknown_lengths(&self) -> UnknownLengths<'tcx> {
        self.with_lengths.unknown_lengths()
    }

    /// The payloads of the enums in the types built so far.
    pub fn enum_payloads(&self) -> rty::EnumPayloads {
        self.kept.borrow().payloads.clone()
    }
}

// TODO: Fold `TypeBuilder::closure_trait_ret` into `closure_trait_call` so that one function
// resolves a closure-typed parameter's whole call signature instead of two halves reporting the
// parameters and the return type separately.
/// What a `Fn`/`FnMut`/`FnOnce` bound says about calling a closure-typed parameter: the parameters
/// of the call, and which of the three traits the bound is. The return type comes separately, from
/// [`TypeBuilder::closure_trait_ret`].
struct ClosureTraitCall {
    params: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
    kind: mir_ty::ClosureKind,
}

/// `s` with every character a symbol name cannot hold replaced by `_`.
fn symbol_chars(s: &str) -> String {
    s.replace(|c: char| !c.is_alphanumeric() && c != '_' && c != '.', "_")
}

/// The sort a closure precondition takes its upvars in.
///
/// An `FnMut` closure receives its upvars behind a `&mut`, whose prophecy is still unconstrained
/// where the precondition has to be discharged; the precondition therefore names their current
/// value rather than the `Mut` pair. `Fn` and `FnOnce` carry no prophecy to drop.
fn pre_upvars_sort(upvars: chc::Sort, closure_kind: mir_ty::ClosureKind) -> chc::Sort {
    match closure_kind {
        mir_ty::ClosureKind::FnMut => upvars.deref(),
        mir_ty::ClosureKind::Fn | mir_ty::ClosureKind::FnOnce => upvars,
    }
}

/// The upvars term matching [`pre_upvars_sort`].
fn pre_upvars_term<V>(upvars: chc::Term<V>, closure_kind: mir_ty::ClosureKind) -> chc::Term<V> {
    match closure_kind {
        mir_ty::ClosureKind::FnMut => upvars.mut_current(),
        mir_ty::ClosureKind::Fn | mir_ty::ClosureKind::FnOnce => upvars,
    }
}

/// The parts of [`TypeBuilder::build_ty_in`] where an unrefined type ([`TypeBuilder::build`]) and
/// a template ([`TemplateTypeBuilder::build`]) differ: the two that allocate predicate variables
/// in a template; and those where a type is built for another purpose than to type a value
/// ([`AtInstance`]).
trait TyMode<'tcx> {
    type Var: chc::Var;
    /// The type of a function pointer with the signature `sig`.
    fn fn_ptr(&mut self, b: &TypeBuilder<'tcx>, sig: mir_ty::FnSig<'tcx>) -> rty::Type<Self::Var>;
    /// The type of the closure type `ty`, when it is not built from its captures in this mode.
    fn closure(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> Option<rty::Type<Self::Var>>;
    /// The type of a type argument `ty` of an enum. Its refinement names no final value of the
    /// argument ([`TypeBuilder::parts_without_finals`]).
    fn enum_arg(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::RefinedType<Self::Var>;
    /// The length `len` of an array type, when it is known.
    fn array_len(&self, b: &TypeBuilder<'tcx>, len: mir_ty::Const<'tcx>) -> Option<rty::ArrayLen> {
        b.array_len(len)
    }
    /// The type of the type parameter or the unresolved associated type `ty`.
    fn unresolved(&mut self, b: &TypeBuilder<'tcx>, ty: mir_ty::Ty<'tcx>) -> rty::Type<Self::Var> {
        match ty.kind() {
            mir_ty::TyKind::Param(ty) => b.translate_param_type(ty).vacuous(),
            mir_ty::TyKind::Alias(_, ty) => b.translate_alias_type(ty).vacuous(),
            kind => unreachable!("resolved type: {kind:?}"),
        }
    }
    /// The type of `ty`, which the logic has no type for.
    fn unsupported(&mut self, b: &TypeBuilder<'tcx>, ty: mir_ty::Ty<'tcx>) -> rty::Type<Self::Var> {
        b.stop_at_unsupported(ty)
    }
}

/// A term over a value, with its sort.
type ValuePart<V> = (chc::Term<V>, chc::Sort);

#[derive(Default)]
struct Unrefined {
    /// Whether a type that the logic has none for was met, which is then opaque; `None` where such
    /// a type ends the analysis.
    met_unsupported: Option<bool>,
}

impl<'tcx> TyMode<'tcx> for Unrefined {
    type Var = rty::Closed;

    fn unsupported(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::Type<rty::Closed> {
        let Some(met_unsupported) = &mut self.met_unsupported else {
            b.stop_at_unsupported(ty)
        };
        *met_unsupported = true;
        rty::Type::opaque()
    }

    fn fn_ptr(
        &mut self,
        b: &TypeBuilder<'tcx>,
        sig: mir_ty::FnSig<'tcx>,
    ) -> rty::Type<rty::Closed> {
        b.unrefined_fn_ptr(self, sig)
    }

    /// An `Fn` or `FnOnce` closure has its captures with the function pointers among them opaque
    /// ([`OpaqueFnPtrs`]). Such a type is where the closure's value is seen from outside its
    /// body, as through a type argument: the body's `pre!` and `post!` say what the value does,
    /// and what the captured pointers do was checked where the value was built, against the
    /// types the body takes them at, which no call of the closure changes. An unrefined pointer
    /// type there would instead state the contract `true` of the pointer the closure holds. An
    /// `FnMut` body may store into its captures what it does not check against those types, so
    /// an `FnMut` closure keeps its captures unrefined.
    fn closure(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> Option<rty::Type<rty::Closed>> {
        let mir_ty::TyKind::Closure(_, args) = ty.kind() else {
            return None;
        };
        if args.as_closure().kind() == mir_ty::ClosureKind::FnMut {
            return None;
        }
        Some(b.build_ty_in(&mut OpaqueFnPtrs, ty))
    }

    fn enum_arg(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::RefinedType<rty::Closed> {
        b.build_in(self, ty)
    }
}

/// An unrefined type whose function pointers are opaque: they relate to no function type, so
/// they neither state nor require a contract.
struct OpaqueFnPtrs;

impl<'tcx> TyMode<'tcx> for OpaqueFnPtrs {
    type Var = rty::Closed;

    fn fn_ptr(
        &mut self,
        _b: &TypeBuilder<'tcx>,
        _sig: mir_ty::FnSig<'tcx>,
    ) -> rty::Type<rty::Closed> {
        rty::Type::opaque()
    }

    fn closure(
        &mut self,
        _b: &TypeBuilder<'tcx>,
        _ty: mir_ty::Ty<'tcx>,
    ) -> Option<rty::Type<rty::Closed>> {
        None
    }

    fn enum_arg(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::RefinedType<rty::Closed> {
        rty::RefinedType::unrefined(b.build_ty_in(self, ty))
    }
}

/// The type a value has at the instance `args` of a body when what is known of it is what the body
/// knows: built as over the body's type parameters, with each parameter, and each associated type
/// that only the instance resolves, the type `used_at` builds at `args`.
struct AtInstance<'a, 'tcx> {
    args: mir_ty::GenericArgsRef<'tcx>,
    used_at: &'a TypeBuilder<'tcx>,
    /// Whether the function pointers are opaque, as in [`OpaqueFnPtrs`].
    opaque_fn_ptrs: bool,
}

impl<'tcx> TyMode<'tcx> for AtInstance<'_, 'tcx> {
    type Var = rty::Closed;

    fn fn_ptr(
        &mut self,
        b: &TypeBuilder<'tcx>,
        sig: mir_ty::FnSig<'tcx>,
    ) -> rty::Type<rty::Closed> {
        if self.opaque_fn_ptrs {
            return OpaqueFnPtrs.fn_ptr(b, sig);
        }
        b.unrefined_fn_ptr(self, sig)
    }

    /// As in [`Unrefined`], which types the closure where it is used.
    fn closure(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> Option<rty::Type<rty::Closed>> {
        let mir_ty::TyKind::Closure(_, args) = ty.kind() else {
            return None;
        };
        if self.opaque_fn_ptrs || args.as_closure().kind() == mir_ty::ClosureKind::FnMut {
            return None;
        }
        let mut opaque = AtInstance {
            opaque_fn_ptrs: true,
            ..*self
        };
        Some(b.build_ty_in(&mut opaque, ty))
    }

    fn enum_arg(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::RefinedType<rty::Closed> {
        b.build_in(self, ty)
    }

    /// The length is a fact of the type itself, which the body has at every instance.
    fn array_len(&self, _b: &TypeBuilder<'tcx>, len: mir_ty::Const<'tcx>) -> Option<rty::ArrayLen> {
        let len = self.used_at.instantiate(len, self.args);
        self.used_at.array_len(len)
    }

    fn unresolved(
        &mut self,
        _b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::Type<rty::Closed> {
        let ty = self.used_at.instantiate(ty, self.args);
        if self.opaque_fn_ptrs {
            return self.used_at.build_ty_in(&mut OpaqueFnPtrs, ty);
        }
        self.used_at.build_ty(ty)
    }
}

impl<'tcx> TypeBuilder<'tcx> {
    pub fn new(
        tcx: mir_ty::TyCtxt<'tcx>,
        def_ids: DefIdCache<'tcx>,
        owner_fn_id: DefId,
        type_params: Rc<RefCell<TypeParamMap<'tcx>>>,
        system: Rc<RefCell<chc::System>>,
        enum_defs: Rc<RefCell<EnumDefs>>,
        length_vars: LengthVars<'tcx>,
    ) -> Self {
        let generics = tcx.generics_of(owner_fn_id);
        let mut param_idx_mapping: HashMap<u32, rty::TypeParamIdx> = Default::default();
        for i in 0..generics.count() {
            let generic_param = generics.param_at(i, tcx);
            match generic_param.kind {
                mir_ty::GenericParamDefKind::Lifetime => {}
                mir_ty::GenericParamDefKind::Type { .. } => {
                    param_idx_mapping.insert(i as u32, param_idx_mapping.len().into());
                }
                mir_ty::GenericParamDefKind::Const { .. } => {}
            }
        }

        tracing::debug!("TypeBuilder is created for {owner_fn_id:?} with param_idx_mapping {param_idx_mapping:#?}.");
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, owner_fn_id);
        Self {
            tcx,
            def_ids,
            owner_fn_id,
            typing_env,
            param_idx_mapping,
            type_params,
            system,
            enum_defs,
            structs_in_progress: Default::default(),
            erases_params: false,
            length_vars,
            unknown_lengths: None,
            kept_lengths: None,
        }
    }

    /// This builder with `!` for each type parameter and each projection of one: the type around
    /// them, to compare with an instance of it. It declares no sort for them.
    pub fn erasing_params(mut self) -> Self {
        self.erases_params = true;
        self
    }

    /// This builder, but the length of an array that has no value here, a const parameter, is a
    /// variable, the same one for the same const. [`build`](Self::build) leaves it out, and at an
    /// instance of the parameter, where the type states it, it is assumed of every value: so the
    /// model of a struct is compared with the types of its fields by the types built here.
    pub fn with_unknown_lengths(&self) -> Self {
        TypeBuilder {
            unknown_lengths: Some(Default::default()),
            ..self.clone()
        }
    }

    /// The lengths without a value here in the types built so far, each with the variable that stands
    /// for it, of a builder that keeps them.
    pub fn unknown_lengths(&self) -> UnknownLengths<'tcx> {
        let lengths = self.unknown_lengths.as_ref();
        lengths.map_or_else(Vec::new, |lengths| lengths.borrow().clone())
    }

    pub fn owner_fn_id(&self) -> DefId {
        self.owner_fn_id
    }

    /// `value`, a type or a constant of another def, at `args`, normalized here.
    pub fn instantiate<T>(&self, value: T, args: mir_ty::GenericArgsRef<'tcx>) -> T
    where
        T: mir_ty::TypeFoldable<mir_ty::TyCtxt<'tcx>>,
    {
        let value = mir_ty::EarlyBinder::bind(value).instantiate(self.tcx, args);
        analyze::normalize(self.tcx, self.typing_env, value)
    }

    /// The type a value of `ty`, a type over this builder's type parameters, has at their instance
    /// `args` when what is known of it is what is known over the parameters. It is the type
    /// `used_at` builds of `ty` at `args`, unless a type has another `Model` there.
    pub fn build_at_instance(
        &self,
        ty: mir_ty::Ty<'tcx>,
        args: mir_ty::GenericArgsRef<'tcx>,
        used_at: &TypeBuilder<'tcx>,
    ) -> rty::Type<rty::Closed> {
        let mut at_instance = AtInstance {
            args,
            used_at,
            opaque_fn_ptrs: false,
        };
        self.build_ty_in(&mut at_instance, ty)
    }

    /// The type of `ty`, or `None` when the logic has no type for a part of it.
    pub fn build_if_supported(&self, ty: mir_ty::Ty<'tcx>) -> Option<rty::Type<rty::Closed>> {
        let mut unrefined = Unrefined {
            met_unsupported: Some(false),
        };
        let ty = self.build_ty_in(&mut unrefined, ty);
        (unrefined.met_unsupported == Some(false)).then_some(ty)
    }

    /// Ends the analysis at `ty`, which the logic has no type for: a struct that contains itself,
    /// whose tuple of fields has no finite form (an enum is a datatype and may), a union, or a
    /// type such as `f64`.
    fn stop_at_unsupported(&self, ty: mir_ty::Ty<'tcx>) -> ! {
        match ty.kind() {
            mir_ty::TyKind::Adt(def, _) if def.is_struct() => self.tcx.dcx().span_fatal(
                self.tcx.def_span(def.did()),
                format!(
                    "thrust: the struct `{ty}` contains itself through its fields, which is not \
                     supported"
                ),
            ),
            mir_ty::TyKind::Adt(def, _) if def.is_union() => self.tcx.dcx().span_fatal(
                self.tcx.def_span(def.did()),
                format!("thrust: the union `{ty}` has no `Model`, which is not supported"),
            ),
            _ => self.tcx.dcx().span_fatal(
                self.tcx.def_span(self.owner_fn_id),
                format!(
                    "thrust: the type `{ty}`, which `{}` uses, has no `Model`, which is not \
                     supported",
                    self.tcx.def_path_str(self.owner_fn_id)
                ),
            ),
        }
    }

    /// The type of a function pointer with the signature `sig` that states no contract.
    fn unrefined_fn_ptr<M: TyMode<'tcx, Var = rty::Closed>>(
        &self,
        m: &mut M,
        sig: mir_ty::FnSig<'tcx>,
    ) -> rty::Type<rty::Closed> {
        let mut params: IndexVec<rty::FunctionParamIdx, _> = sig
            .inputs()
            .iter()
            .map(|ty| self.build_in(m, *ty).vacuous())
            .collect();
        // A function without parameters has a unit one in its type, as the template builder
        // gives it, so that a function of either kind is a value of this pointer type.
        if params.is_empty() {
            params.push(rty::RefinedType::unrefined(rty::Type::unit()));
        }
        let ret = self.build_in(m, sig.output());
        rty::FunctionType::new(params, ret.vacuous()).into()
    }

    /// Registers the definition of the enum `def_id` in the crate's enum definitions, unless it is
    /// registered or being built, so that the facts of its payloads can be read wherever a type
    /// this builder makes is used (`rty::RefinedType::formula_with`).
    fn register_enum_def(&self, def_id: DefId) {
        if !self.enum_defs.borrow_mut().start_building(def_id) {
            return;
        }
        let def = self.build_enum_def(def_id);
        self.enum_defs.borrow_mut().insert(def_id, def);
    }

    /// The definition of the enum `def_id`: its variants with their discriminants and the types
    /// of their fields over the enum's own type parameters.
    pub fn build_enum_def(&self, def_id: DefId) -> rty::EnumDatatypeDef {
        let adt = self.tcx.adt_def(def_id);
        let builder = TypeBuilder::new(
            self.tcx,
            self.def_ids.clone(),
            def_id,
            self.type_params.clone(),
            self.system.clone(),
            self.enum_defs.clone(),
            self.length_vars.clone(),
        );

        let name = refine::datatype_symbol(self.tcx, def_id);
        let variants: IndexVec<_, _> = adt
            .variants()
            .iter()
            .zip(adt.discriminants(self.tcx))
            .map(|(variant, (_, discr))| {
                let discr = discr_value(self.tcx, discr);
                let field_tys = variant
                    .fields
                    .iter()
                    .map(|field| builder.build(self.tcx.type_of(field.did).instantiate_identity()))
                    .collect();
                rty::EnumVariantDef {
                    name: refine::variant_symbol(&name, variant.name),
                    discr,
                    field_tys,
                }
            })
            .collect();

        let generics = self.tcx.generics_of(def_id);
        let ty_params = (0..generics.count())
            .filter(|idx| {
                matches!(
                    generics.param_at(*idx, self.tcx).kind,
                    mir_ty::GenericParamDefKind::Type { .. }
                )
            })
            .count();
        tracing::debug!(?def_id, ?name, ?ty_params, "ty_params count");

        rty::EnumDatatypeDef {
            name,
            ty_params,
            variants,
        }
    }

    /// Returns the def_id of the declaration site of the given type parameter.
    ///
    /// For impl methods, an inherited parameter (e.g. the impl's `I`) reports
    /// the def_id of the parameter declared on the impl block, so all uses
    /// of that parameter across the impl's methods share a single cache key.
    pub fn param_def_id(&self, ty: &mir_ty::ParamTy) -> DefId {
        let generics = self.tcx.generics_of(self.owner_fn_id);
        generics.param_at(ty.index as usize, self.tcx).def_id
    }

    /// Returns the local index of a type parameter within the declaring item,
    /// skipping lifetime and const parameters. This is the position used for
    /// monomorphization of generic arguments.
    pub fn param_local_idx(&self, ty: &mir_ty::ParamTy) -> u32 {
        let idx = self
            .param_idx_mapping
            .get(&ty.index)
            .expect("unknown type param idx");
        u32::from(*idx)
    }

    fn translate_param_type(&self, ty: &mir_ty::ParamTy) -> rty::Type<rty::Closed> {
        if self.erases_params {
            return rty::Type::never();
        }
        // FIXME:
        // `__ThrustSelf` is currently treated as a distinct `ParamTy` from `Self`,
        // which can lead to cache/key mismatches (e.g. in `TypeParamMap`).
        //
        // We currently normalize it here as a workaround, but this should be done
        // earlier during type translation/analysis so that all internal
        // representations consistently use the canonical `Self` parameter.
        if ty.name.as_str() == "__ThrustSelf" {
            let parent_def_id = self.tcx.parent(self.owner_fn_id);
            let self_ty_def = self
                .tcx
                .generics_of(parent_def_id)
                .own_params
                .iter()
                .find(|ty| ty.name.as_str() == "Self")
                .expect("Type parameter `Self` is not found.");

            let self_ty = mir_ty::ParamTy::new(self_ty_def.index, self_ty_def.name);
            tracing::debug!("replace {ty:?} with {self_ty:?}.");
            return self.translate_param_type(&self_ty);
        }
        let param_local_idx = self.param_local_idx(ty);

        let param_def_id = self.param_def_id(ty);
        tracing::debug!("translating ParamTy {ty:?} (decl={param_def_id:?})...");

        let mut type_params = self.type_params.borrow_mut();
        let forall_sort_idx = type_params
            .entry(TypeParam::GenericType {
                param_def_id,
                local_idx: param_local_idx,
            })
            .or_insert_with(|| {
                let desc = format!("ParamTy {:?} (decl={:?})", ty, param_def_id);
                let debug_info = chc::DebugInfo::default().with_context("type_param", desc.clone());
                let idx = self.system.borrow_mut().new_forall_sort(debug_info);
                tracing::debug!("issue the new ForallSortIdx {} for {desc}.", idx);
                idx
            });
        rty::ParamType::new(rty::TypeParamIdx::from(param_local_idx), *forall_sort_idx).into()
    }

    fn translate_alias_type(&self, ty: &mir_ty::AliasTy<'tcx>) -> rty::Type<rty::Closed> {
        let projection = mir_ty::Ty::new_projection(self.tcx, ty.def_id, ty.args);
        if let Ok(normalized) = self
            .tcx
            .try_normalize_erasing_regions(self.typing_env, projection)
        {
            if normalized != projection {
                tracing::debug!(
                    "alias projection {:#?} normalized to {:#?}",
                    projection,
                    normalized
                );
                return self.build_ty(normalized);
            }
        }
        if self.erases_params {
            return rty::Type::never();
        }

        // `<T as Model>::Ty` that rustc cannot normalize because `T` contains a
        // projection that is stuck (an associated type of an instantiation that
        // satisfies no impl, such as `<Map<Range, Closure<..>> as Iterator>::Item`
        // where the closure model does not implement `Fn`). The model of `T` is
        // what `build` computes structurally, so take it rather than standing a
        // forall sort for the whole of `T`'s model: a `Seq<..>` binder would
        // otherwise lose its sequence sort.
        if Some(ty.def_id) == self.def_ids.model_ty() {
            let modeled = ty.args.type_at(0);
            tracing::debug!(
                "alias projection {:#?} is the model of {:#?}; built structurally",
                projection,
                modeled
            );
            return self.build_ty(modeled);
        }

        // The sort of a projection is one, whichever lengths and widths the type it is in keeps.
        let plain = TypeBuilder {
            kept_lengths: None,
            unknown_lengths: None,
            ..self.clone()
        };
        let args: Vec<_> = ty.args.types().map(|t| plain.build_ty(t)).collect();
        // The arguments' sorts do not tell two projections apart (`<(T, A) as Tr>::Out` and
        // `<(T, B) as Tr>::Out` for two structs of one sort); their Rust types do.
        let args_symbol = self.generic_args_symbol(ty.args);
        let mut type_params = self.type_params.borrow_mut();
        tracing::debug!(?type_params);
        let index = type_params
            .entry(TypeParam::AssocType(ty.def_id, args.clone(), args_symbol))
            .or_insert_with(|| {
                let desc = format!(
                    "AliasTy {:?} with (def_id = {:?}, args = {:?})",
                    ty, ty.def_id, args
                );
                let debug_info = chc::DebugInfo::default().with_context("type_param", desc.clone());
                let idx = self.system.borrow_mut().new_forall_sort(debug_info);
                tracing::debug!("issue the new ForallSortIdx {} for {desc}.", idx);
                idx
            });

        rty::AliasType::new(*index, args).into()
    }

    /// Replaces {closure} types with thrust_models::Closure<{closure}>.
    ///
    /// Ideally, we want to have `impl<F> Model for F where F: Fn` instead of this and let
    /// normalization do the work. However, it doesn't work:
    /// 1. it simply conflicts with other blanket impls
    /// 2. attempts to fake the impl via override_queries have failed so far
    fn replace_closure_model(&self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
        let Some(closure_model_id) = self.def_ids.closure_model() else {
            return ty;
        };

        struct ReplaceClosureModel<'tcx> {
            tcx: mir_ty::TyCtxt<'tcx>,
            closure_model_id: DefId,
        }

        use mir_ty::TypeFoldable;
        impl<'tcx> mir_ty::TypeFolder<mir_ty::TyCtxt<'tcx>> for ReplaceClosureModel<'tcx> {
            fn cx(&self) -> mir_ty::TyCtxt<'tcx> {
                self.tcx
            }

            fn fold_ty(&mut self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
                use mir_ty::TypeSuperFoldable;
                if let mir_ty::TyKind::Closure(_, args) = ty.kind() {
                    let args = self
                        .tcx
                        .mk_args(&[args.as_closure().tupled_upvars_ty().into()]);
                    let adt_def = self.tcx.adt_def(self.closure_model_id);
                    return mir_ty::Ty::new_adt(self.tcx, adt_def, args);
                }
                // A function item is a closure without captures: its model is the unit.
                if let mir_ty::TyKind::FnDef(..) = ty.kind() {
                    let args = self.tcx.mk_args(&[self.tcx.types.unit.into()]);
                    let adt_def = self.tcx.adt_def(self.closure_model_id);
                    return mir_ty::Ty::new_adt(self.tcx, adt_def, args);
                }
                ty.super_fold_with(self)
            }
        }

        ty.fold_with(&mut ReplaceClosureModel {
            tcx: self.tcx,
            closure_model_id,
        })
    }

    /// The typing environment extended with `P: Model` for every type parameter `P` of `ty`.
    ///
    /// The model of a parameter is built as the parameter itself, bound or not, so an impl such
    /// as `impl<I, T: Model> Model for Wrap<I, T>` applies to `Wrap<I, T>` in a function that
    /// leaves `T` unbounded, and the type gets the same lowering as it has where `T` is bound.
    fn params_are_models(
        &self,
        model_ty_def_id: DefId,
        ty: mir_ty::Ty<'tcx>,
    ) -> mir_ty::TypingEnv<'tcx> {
        use rustc_middle::ty::Upcast as _;
        let model_trait = self.tcx.parent(model_ty_def_id);
        let assumed = ty.walk().filter_map(|arg| match arg.kind() {
            mir_ty::GenericArgKind::Type(t) if matches!(t.kind(), mir_ty::TyKind::Param(_)) => {
                let trait_ref = mir_ty::TraitRef::new(self.tcx, model_trait, [t]);
                Some(trait_ref.upcast(self.tcx))
            }
            _ => None,
        });
        let clauses = self.tcx.mk_clauses_from_iter(
            self.typing_env
                .param_env
                .caller_bounds()
                .iter()
                .chain(assumed),
        );
        mir_ty::TypingEnv {
            param_env: mir_ty::ParamEnv::new(clauses),
            ..self.typing_env
        }
    }

    pub fn resolve_model_ty(&self, orig_ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
        let replaced = self.replace_closure_model(orig_ty);

        let Some(model_ty_def_id) = self.def_ids.model_ty() else {
            return replaced;
        };
        // Normalize with the closure types intact first: an impl bound such as
        // `F: Fn(..)` holds of the closure itself and not of its `Closure<..>`
        // model, so a projection through such an impl (`<Map<Range, {closure}>
        // as Iterator>::Item`) resolves only on the original type. The closure
        // models are put in place on the result.
        for (params_are_models, ty) in [(false, orig_ty), (false, replaced), (true, orig_ty)] {
            let typing_env = if params_are_models {
                self.params_are_models(model_ty_def_id, ty)
            } else {
                self.typing_env
            };
            let args = self.tcx.mk_args(&[ty.into()]);
            tracing::debug!("generic args are {:#?}.", args);
            let projection_ty = mir_ty::Ty::new_projection(self.tcx, model_ty_def_id, args);
            let Ok(normalized_ty) = self
                .tcx
                .try_normalize_erasing_regions(typing_env, projection_ty)
            else {
                continue;
            };
            tracing::debug!(
                "the type {:#?} is normalized as the type {:#?}.",
                orig_ty,
                normalized_ty
            );
            // A partly normalized result is still progress: `build` expands the
            // `Model::Ty` projections left inside it. Only a result that still
            // projects `ty` itself has to be rejected, or `build` would come back here.
            let stuck_on_ty = normalized_ty.walk().any(|arg| {
                if let mir_ty::GenericArgKind::Type(t) = arg.kind() {
                    matches!(
                        t.kind(),
                        mir_ty::TyKind::Alias(_, alias_ty)
                            if alias_ty.def_id == model_ty_def_id && alias_ty.args.type_at(0) == ty
                    )
                } else {
                    false
                }
            });
            if !stuck_on_ty {
                return self.replace_closure_model(normalized_ty);
            }
        }
        // The type itself may still normalize where its model does not, and only with the
        // closure types intact: left as the projection `<Filter<I, {closure}> as Iterator>::Item`,
        // it would get a forall sort of its own apart from the sort of the type it stands for.
        let normalized = self
            .tcx
            .try_normalize_erasing_regions(self.typing_env, orig_ty)
            .unwrap_or(orig_ty);
        let replaced = self.replace_closure_model(normalized);
        tracing::debug!(
            "the type {:#?} is replaced as the {:#?}.",
            orig_ty,
            replaced
        );
        replaced
    }

    /// The model that an injected impl gives the std struct `adt` at `args`, of which one has no
    /// `Model`, so that rustc does not select the impl: `Final<Option<P>>` for a `JoinHandle<P>` of
    /// a struct `P` of the crate, whose impl is over `T: Model`. The model of the argument is built
    /// from its structure, as everywhere else. `None` without the specifications of threads, and
    /// if no impl over `T: Model` alone gives the struct a model, or if its model is itself
    /// (`Range`), whose fields are then its model.
    fn std_struct_model(
        &self,
        adt: mir_ty::AdtDef<'tcx>,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> Option<mir_ty::Ty<'tcx>> {
        use mir_ty::TypeFoldable as _;
        if adt.did().is_local() || !self.def_ids.has_thread_specs() {
            return None;
        }
        let tcx = self.tcx;
        let model_ty = self.def_ids.model_ty()?;
        let model_trait = tcx.parent(model_ty);
        // Only a `T: Model` may fail to hold of `args`: no other bound is checked here.
        let requires_only_models = |impl_did| {
            let predicates = tcx.predicates_of(impl_did).predicates;
            predicates.iter().all(|(predicate, _)| {
                predicate.as_trait_clause().is_some_and(|bound| {
                    bound.def_id() == model_trait
                        || tcx.is_lang_item(bound.def_id(), rustc_hir::LangItem::Sized)
                        || tcx.is_lang_item(bound.def_id(), rustc_hir::LangItem::MetaSized)
                })
            })
        };
        let (impl_did, impl_args) = tcx.all_impls(model_trait).find_map(|impl_did| {
            if !analyze::is_injected_std(tcx, impl_did.as_local()?)
                || !requires_only_models(impl_did)
            {
                return None;
            }
            let impl_ty = tcx.type_of(impl_did).instantiate_identity();
            let self_args = match impl_ty.kind() {
                mir_ty::TyKind::Adt(impl_adt, self_args) if impl_adt.did() == adt.did() => {
                    *self_args
                }
                _ => return None,
            };
            let impl_args = tcx
                .generics_of(impl_did)
                .own_params
                .iter()
                .map(|param| {
                    let param = tcx.mk_param_from_def(param);
                    let idx = self_args.iter().position(|arg| arg == param)?;
                    Some(args[idx])
                })
                .collect::<Option<Vec<_>>>()?;
            // The impl may be one for another instance of the struct.
            let impl_args = tcx.mk_args(&impl_args);
            let covered = mir_ty::EarlyBinder::bind(self_args).instantiate(tcx, impl_args);
            (tcx.erase_regions(covered) == tcx.erase_regions(args)).then_some((impl_did, impl_args))
        })?;
        let model = tcx
            .type_of(*tcx.impl_item_implementor_ids(impl_did).get(&model_ty)?)
            .instantiate_identity()
            .fold_with(&mut mir_ty::BottomUpFolder {
                tcx,
                ty_op: |ty| match ty.kind() {
                    mir_ty::TyKind::Alias(mir_ty::AliasTyKind::Projection, alias)
                        if alias.def_id == model_ty =>
                    {
                        alias.args.type_at(0)
                    }
                    _ => ty,
                },
                lt_op: |lt| lt,
                ct_op: |ct| ct,
            });
        if model.ty_adt_def().is_some_and(|model_adt| model_adt == adt) {
            return None;
        }
        Some(mir_ty::EarlyBinder::bind(model).instantiate(tcx, impl_args))
    }

    /// The field of the struct `ty` that *is* the whole value in the logic, so that reading it
    /// -- or building the struct out of it -- is the identity rather than a projection.
    ///
    /// A struct whose `Model::Ty` is the model of one of its fields does not survive as a
    /// struct here: [`build`](Self::build) resolves it to that model and the struct's own
    /// fields are never traversed. A field access then has nothing to project out of, and the
    /// field index would otherwise be read as an index into the model -- the first field of
    /// `IndexVec { raw: Vec<T>, _marker: PhantomData<I> }` and the first component of the
    /// `(elements, length)` pair its model is are both `0`, so `.raw` would silently come back
    /// as the element array instead of the whole sequence.
    ///
    /// The struct is user code that cannot be marked -- unlike `Closure<T>` and `Ghost<T>`,
    /// which are lowered through their content by an attribute -- so this is checked: exactly
    /// one field is not of singleton sort, and the struct's model [`holds`] its values. That keeps
    /// the answer in step with the lowering actually chosen: where the model cannot be resolved
    /// and the struct is traversed after all, the fields really are projections and this says
    /// so. The other fields are inert, so the identity does not drop anything the model carries.
    pub fn transparent_field(&self, ty: mir_ty::Ty<'tcx>) -> Option<usize> {
        self.with_unknown_lengths().only_field(ty, holds)
    }

    /// The field whose value is that of a struct `ty` built from its fields: as
    /// [`transparent_field`](Self::transparent_field), but the model may have facts that the field
    /// lacks, which are then to be proved of the value built.
    pub fn field_built_from(&self, ty: mir_ty::Ty<'tcx>) -> Option<usize> {
        self.only_field(ty, |model, field| model.to_sort() == field.to_sort())
    }

    /// Whether the model of the struct or enum `ty` has the form of the value built from its fields
    /// and states more of it than their types do, so that verified code may build `ty` but not
    /// use its fields ([`models_field`](Self::models_field)).
    pub fn is_model_narrower_than_fields(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        let types = self.with_unknown_lengths();
        let Some(from_fields) = types.type_from_fields(ty) else {
            return false;
        };
        let model = types.build(ty).ty;
        from_fields.to_sort() == model.to_sort() && !rty::has_facts_of(&from_fields, &model, None)
    }

    /// The lengths of arrays that the model of `ty` states and `got`, the type of what a value of `ty`
    /// is made of, does not, and the variables in them ([`Self::unknown_lengths`]). `None` when there
    /// is no such length.
    pub fn lengths_to_prove(
        &self,
        ty: mir_ty::Ty<'tcx>,
        got: impl FnOnce(&Self) -> Option<rty::Type<rty::Closed>>,
    ) -> Option<(rty::Refinement<rty::Closed>, UnknownLengths<'tcx>)> {
        let types = self.with_unknown_lengths();
        let lengths = rty::lengths_to_prove(&got(&types)?, &types.build(ty).ty);
        (!lengths.is_top()).then(|| (lengths, types.unknown_lengths()))
    }

    /// Whether the model of the struct or enum `ty` states the length of an array that the types of
    /// the fields do not state, and a const parameter here is one of the lengths compared.
    pub fn is_unknown_length_to_prove(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        let lengths = self.lengths_to_prove(ty, |types| types.type_from_fields(ty));
        lengths.is_some_and(|(_, unknown)| !unknown.is_empty())
    }

    /// Whether the model of `ty` states more of what is behind a `&mut` than `got`, the type of what a
    /// value of `ty` is made of, does ([`rty::states_more_behind_mut`]).
    pub fn states_more_behind_mut(
        &self,
        ty: mir_ty::Ty<'tcx>,
        got: impl FnOnce(&Self) -> Option<rty::Type<rty::Closed>>,
    ) -> bool {
        let types = self.with_unknown_lengths();
        let model = types.build(ty).ty;
        got(&types)
            .filter(|got| got.to_sort() == model.to_sort())
            .is_some_and(|got| rty::states_more_behind_mut(&got, &model))
    }

    /// The field of the struct `ty` when it is the only one not of singleton sort and
    /// `is_model_of` holds of the struct's model and it.
    fn only_field(
        &self,
        ty: mir_ty::Ty<'tcx>,
        is_model_of: impl Fn(&rty::Type<rty::Closed>, &rty::Type<rty::Closed>) -> bool,
    ) -> Option<usize> {
        let mir_ty::TyKind::Adt(def, args) = ty.kind() else {
            return None;
        };
        if !def.is_struct() {
            return None;
        }
        let model = self.build(ty).ty;
        let mut live = def.all_fields().enumerate().filter_map(|(idx, field)| {
            let field = self.build(field.ty(self.tcx, args)).ty;
            (!field.to_sort().is_singleton()).then_some((idx, field))
        });
        match (live.next(), live.next()) {
            (Some((idx, field)), None) if is_model_of(&model, &field) => Some(idx),
            _ => None,
        }
    }

    /// Whether the logic has every value of the field `idx`, a `field_ty`, of the struct or enum
    /// `ty`: the struct is [transparent](Self::transparent_field), or its model is a tuple whose
    /// component `idx` [`holds`] the field; the model of the enum holds the enum of its type
    /// arguments' models. A tuple without a component `idx` is reported where the field is read.
    pub fn models_field(
        &self,
        ty: mir_ty::Ty<'tcx>,
        idx: FieldIdx,
        field_ty: mir_ty::Ty<'tcx>,
    ) -> bool {
        if self.transparent_field(ty).is_some() {
            return true;
        }
        let types = self.with_unknown_lengths();
        let model = types.build(ty).ty;
        if ty.is_enum() {
            let from_fields = types.type_from_fields(ty);
            return from_fields.is_some_and(|from_fields| holds(&model, &from_fields));
        }
        let Some(tuple) = model.as_tuple() else {
            return false;
        };
        // elaboration: all fields are boxed
        let component = tuple
            .elems
            .get(idx.as_usize())
            .and_then(|elem| elem.ty.as_pointer());
        component.is_none_or(|component| holds(&component.elem.ty, &types.build(field_ty).ty))
    }

    /// The type of a value of the struct, enum or tuple `ty` as the types of its fields state it,
    /// in the form of the value built from them: that of its
    /// [`field_built_from`](Self::field_built_from), the tuple of all fields, or the enum at the
    /// models of its type arguments. `None` for another type, and when the logic has no type for a
    /// field, as no field of such a value can be read.
    pub fn type_from_fields(&self, ty: mir_ty::Ty<'tcx>) -> Option<rty::Type<rty::Closed>> {
        let build = |ty| self.build_if_supported(ty);
        if let mir_ty::TyKind::Adt(def, args) = ty.kind() {
            if def.is_enum() {
                let args = args
                    .types()
                    .map(|ty| build(ty).map(rty::RefinedType::unrefined));
                let symbol = refine::datatype_symbol(self.tcx, def.did());
                return Some(rty::EnumType::new(symbol, args.collect::<Option<_>>()?).into());
            }
        }
        let field_tys = analyze::field_tys(self.tcx, self.typing_env, ty)?;
        let mut fields: Vec<_> = field_tys.into_iter().map(build).collect::<Option<_>>()?;
        if let Some(idx) = self.field_built_from(ty) {
            return Some(fields.swap_remove(idx));
        }
        // elaboration: all fields are boxed
        let fields = fields
            .into_iter()
            .map(|ty| rty::PointerType::own(ty).into());
        Some(rty::TupleType::new(fields.collect()).into())
    }

    /// The types of the fields of a tuple or a struct, when the logic has its value as a tuple of
    /// them.
    pub fn tuple_fields(&self, ty: mir_ty::Ty<'tcx>) -> Option<Vec<mir_ty::Ty<'tcx>>> {
        let field_tys = analyze::field_tys(self.tcx, self.typing_env, ty)?;
        self.is_tuple_of(ty, &field_tys).then_some(field_tys)
    }

    /// Whether the logic has a value of `ty` as the tuple of the values of `part_tys`.
    ///
    /// The type of a part is built only while the parts before it agree: a written `Model` may
    /// stand for a field whose type the logic does not have (a `MaybeUninit`).
    fn is_tuple_of(&self, ty: mir_ty::Ty<'tcx>, part_tys: &[mir_ty::Ty<'tcx>]) -> bool {
        let built = self.build(ty).ty;
        let Some(tuple) = built.as_tuple() else {
            return false;
        };
        // elaboration: all fields are boxed
        tuple.elems.len() == part_tys.len()
            && tuple.elems.iter().zip(part_tys).all(|(elem, part_ty)| {
                elem.ty.to_sort() == chc::Sort::box_(self.build(*part_ty).to_sort())
            })
    }

    /// The parts of a value of `ty` that are ghosts, as [`rty::Type::resolution`] takes the parts
    /// that dropping the value leaves unresolved.
    ///
    /// A `Ghost` is a snapshot, as Creusot's `Snapshot`, which `structural_resolve`
    /// (`creusot/src/backend/resolve.rs`) stops at: a `&mut` in it is a second name of a borrow
    /// that the program still uses, whose final value the end of the ghost says nothing about.
    /// The type the logic gives a value has the content of a ghost in its place, so the ghosts are
    /// found in the Rust type. A value that the logic does not have as Rust does (a written
    /// `Model`, a std type's model) is left unresolved as a whole, unless the ghosts it may hold
    /// have nothing to resolve. So is an enum where `resolution` stops ([`rty::stops_at_enum`]).
    pub fn ghost_parts(&self, ty: mir_ty::Ty<'tcx>) -> Vec<rty::PartPath> {
        self.ghost_parts_within(ty, &mut Vec::new())
    }

    /// [`Self::ghost_parts`] of a value inside the payloads of the enums `enclosing`.
    fn ghost_parts_within(
        &self,
        ty: mir_ty::Ty<'tcx>,
        enclosing: &mut Vec<mir_ty::Ty<'tcx>>,
    ) -> Vec<rty::PartPath> {
        if self.ghost_content(ty).is_some() {
            return vec![rty::PartPath::new()];
        }
        if !self.may_hold_resolvable_ghost(ty) {
            return Vec::new();
        }
        if let Some(content) = ty.boxed_ty() {
            return self.ghost_parts_within(content, enclosing);
        }
        let is_enum = ty.is_enum();
        if is_enum && rty::stops_at_enum(enclosing, &ty) {
            return vec![rty::PartPath::new()];
        }
        let Some(part_tys) = self.resolved_part_tys(ty) else {
            return vec![rty::PartPath::new()];
        };
        if is_enum {
            enclosing.push(ty);
        }
        let mut ghosts = Vec::new();
        for (idx, part_ty) in part_tys.into_iter().enumerate() {
            let within = self.ghost_parts_within(part_ty, enclosing).into_iter();
            ghosts.extend(within.map(|path| [vec![idx], path].concat()));
        }
        if is_enum {
            enclosing.pop();
        }
        ghosts
    }

    /// Adds to `parts` the parts of `value`, of type `ty`, that a refinement nested in a type may
    /// name, and gives `value` rebuilt from them: `Some` of a part's index, `None` where a final
    /// value of a `&mut` is or may be. The refinement is of a value of type `payload`, of which
    /// `value` is a part or the whole.
    ///
    /// A nested refinement holds of a place for as long as the place has the type, and so of the
    /// final value of a borrow into it: that is assumed as soon as the borrow is made, and each
    /// write through the borrow is checked under it. Where the borrow goes through a `&mut` in the
    /// value, the final value of that `&mut` is the borrow's. A refinement that named it would
    /// therefore be assumed of what a write stores before the write is checked.
    ///
    /// Of an enum or a sequence that may hold a final value nothing is left, nor of such a value
    /// that the logic does not have as Rust does.
    fn parts_without_finals<V: chc::Var>(
        &self,
        payload: mir_ty::Ty<'tcx>,
        ty: mir_ty::Ty<'tcx>,
        value: chc::Term<V>,
        parts: &mut Vec<ValuePart<V>>,
    ) -> chc::Term<Option<usize>> {
        if !self.may_hold_final_value_of(ty, payload) {
            parts.push((value, self.build(ty).to_sort()));
            return chc::Term::var(Some(parts.len() - 1));
        }
        let mut without_finals = |ty, value| self.parts_without_finals(payload, ty, value, parts);
        if let Some(content) = self.ghost_content(ty) {
            return without_finals(content, value);
        }
        if let Some(borrowed) = self.mutably_borrowed_ty(ty) {
            let current = without_finals(borrowed, value.mut_current());
            return chc::Term::mut_(current, chc::Term::var(None));
        }
        let shared = match ty.kind() {
            mir_ty::TyKind::Ref(_, content, mir_ty::Mutability::Not) => Some(*content),
            _ => ty.boxed_ty(),
        };
        if let Some(content) = shared {
            return without_finals(content, value.box_current()).boxed();
        }
        if ty.is_enum() {
            return chc::Term::var(None);
        }
        let Some(part_tys) = self.resolved_part_tys(ty) else {
            return chc::Term::var(None);
        };
        let rebuilt = part_tys.into_iter().enumerate().map(|(idx, part_ty)| {
            // elaboration: all fields are boxed
            let part = value.clone().tuple_proj(idx).box_current();
            without_finals(part_ty, part).boxed()
        });
        chc::Term::tuple(rebuilt.collect())
    }

    /// Stops where `refinement`, written at `steps` into the type `ty` of a parameter or a result of
    /// a function with parameters of `param_tys`, is nested in a type and names a final value
    /// ([`Self::parts_without_finals`]): one in the value it refines, or one in a parameter, which
    /// may be a ghost of the same borrow.
    fn reject_nested_final(
        &self,
        param_tys: &[mir_ty::Ty<'tcx>],
        mut ty: mir_ty::Ty<'tcx>,
        steps: &[rty::TypePositionStep],
        refinement: &rty::Refinement<rty::FunctionParamIdx>,
    ) {
        // A refinement in a `fn` pointer type names the parameters of that type.
        let mut param_tys = param_tys;
        let mut whole_ty = ty;
        let mut nested = false;
        for step in steps {
            (ty, nested) = match (step, ty.kind()) {
                (rty::TypePositionStep::TypeArg(idx), mir_ty::TyKind::Adt(_, args)) => {
                    (args.types().nth(*idx).expect("a type argument"), true)
                }
                (rty::TypePositionStep::TypeArg(_), mir_ty::TyKind::Ref(_, content, _)) => {
                    (*content, true)
                }
                (rty::TypePositionStep::Param(idx), mir_ty::TyKind::FnPtr(sig, _)) => {
                    param_tys = sig.skip_binder().inputs();
                    whole_ty = param_tys[idx.index()];
                    (whole_ty, false)
                }
                (rty::TypePositionStep::Return, mir_ty::TyKind::FnPtr(sig, _)) => {
                    param_tys = sig.skip_binder().inputs();
                    whole_ty = sig.skip_binder().output();
                    (whole_ty, false)
                }
                // `install_refinement_at` stops at any other type.
                _ => return,
            };
        }
        // A value without a borrow in it brings the refinement only to places that are borrowed after
        // the values it names were made: what an older `&mut` borrows keeps its own refinement when
        // the value is stored there.
        if !nested || !self.may_hold_final_value_of(whole_ty, self.tcx.types.unit) {
            return;
        }
        let without_finals = |named_ty, idx| {
            let named = chc::Term::<rty::FunctionParamIdx>::var(idx);
            self.parts_without_finals(ty, named_ty, named, &mut Vec::new())
        };
        let of_parts = refinement.body.clone().subst_var(|var| match var {
            rty::RefinedTypeVar::Value => without_finals(ty, rty::FunctionParamIdx::from(0_usize)),
            rty::RefinedTypeVar::Free(idx) => without_finals(param_tys[idx.index()], idx),
            rty::RefinedTypeVar::Existential(_) => chc::Term::var(Some(0)),
        });
        if of_parts.relevant_vars().contains(&None) {
            self.tcx
                .dcx()
                .struct_span_fatal(
                    self.tcx.def_span(self.owner_fn_id),
                    "thrust: a refinement nested in a type names the final value of a `&mut`",
                )
                .with_help(
                    "state it of the whole parameter or result, as in \
                     `requires(exists(|p: Mut<Int>| x == Some(p) && !p == 1))`",
                )
                .emit();
        }
    }

    /// The type a ghost of type `ty` is a snapshot of; `None` where `ty` is no ghost.
    fn ghost_content(&self, ty: mir_ty::Ty<'tcx>) -> Option<mir_ty::Ty<'tcx>> {
        match ty.kind() {
            mir_ty::TyKind::Adt(adt, args) if Some(adt.did()) == self.def_ids.ghost_model() => {
                Some(args.type_at(0))
            }
            _ => None,
        }
    }

    /// Whether a value of `ty` may hold a ghost, not counting those behind a reference, whose
    /// content has something that dropping the value would resolve.
    fn may_hold_resolvable_ghost(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        analyze::reaches(self.tcx, self.typing_env, ty, |ty| {
            if let Some(content) = self.ghost_content(ty) {
                return if self.may_be_resolved(content) {
                    Reach::Found
                } else {
                    Reach::Stop
                };
            }
            match ty.kind() {
                mir_ty::TyKind::Ref(..) | mir_ty::TyKind::RawPtr(..) => Reach::Stop,
                _ => Reach::Parts,
            }
        })
    }

    /// Whether [`rty::Type::resolution`] may say something of a value of `ty`: the logic may have
    /// a `&mut` in it, by its Rust type or by a written `Model`, or a value of a type parameter,
    /// which an opaque predicate resolves. An associated type may be the model of a parameter.
    fn may_be_resolved(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        analyze::reaches(self.tcx, self.typing_env, ty, |ty| match ty.kind() {
            mir_ty::TyKind::Ref(_, _, mir_ty::Mutability::Mut)
            | mir_ty::TyKind::Param(_)
            | mir_ty::TyKind::Alias(..) => Reach::Found,
            mir_ty::TyKind::Ref(..) | mir_ty::TyKind::RawPtr(..) => Reach::Stop,
            mir_ty::TyKind::Adt(adt, _) if Some(adt.did()) == self.def_ids.mut_model() => {
                Reach::Found
            }
            _ => Reach::PartsAndModel(self.resolve_model_ty(ty)),
        })
    }

    /// Whether a specification can read the final value of a `&mut` in a value of `ty`: the logic
    /// may have a `&mut` in it, also behind a shared reference, by its Rust type or by a written
    /// `Model`, or a value of a type parameter or a trait object, which may stand for one.
    pub fn may_hold_final_value(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.any_part(ty, |ty| {
            let is_open = matches!(
                ty.kind(),
                mir_ty::TyKind::Param(_) | mir_ty::TyKind::Alias(..) | mir_ty::TyKind::Dynamic(..)
            );
            is_open || self.has_final_value(ty)
        })
    }

    /// Whether `!` reads a final value of `ty`: a `&mut`, its model, or a final value a model
    /// keeps apart (`Final`).
    pub fn has_final_value(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        match ty.kind() {
            mir_ty::TyKind::Ref(_, _, mutability) => mutability.is_mut(),
            mir_ty::TyKind::Adt(adt, _) => {
                let models = [self.def_ids.mut_model(), self.def_ids.final_model()];
                models.contains(&Some(adt.did()))
            }
            _ => false,
        }
    }

    /// Whether a value of `ty` may hold one whose model is a final value kept apart (`Final`), such
    /// as the handle of a thread, also behind a reference.
    pub fn may_hold_final_model(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.any_part(ty, |ty| {
            ty.ty_adt_def()
                .is_some_and(|adt| Some(adt.did()) == self.def_ids.final_model())
        })
    }

    /// Whether a value of `ty` has a part whose type says that it is a final value.
    pub fn shows_final_value(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.any_part(ty, |ty| self.has_final_value(ty))
    }

    /// Whether a ghost in a value of `ty` may keep a value whose type holds itself through a `&mut`.
    /// The answer is yes as well for a type with too many parts to look at if one may be a ghost.
    pub fn may_hold_ghost_of_own_borrow(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.find_part(ty, |part| {
            self.ghost_content(part)
                .is_some_and(|content| self.may_hold_own_borrow(content))
        })
        .unwrap_or_else(|| self.definitions_name_ghost(ty))
    }

    /// Whether `ty`, or the definition of a type that a value of it may hold, names a ghost. Each
    /// definition is looked at once, whatever its instances are. An associated type may be that of
    /// any impl in the crate; one of another crate cannot name `Ghost`.
    fn definitions_name_ghost(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        let tcx = self.tcx;
        let written = |def_id: DefId| tcx.type_of(def_id).instantiate_identity();
        let mut pending: Vec<_> = tcx
            .iter_local_def_id()
            .map(LocalDefId::to_def_id)
            .filter(|def_id| tcx.impl_of_assoc(*def_id).is_some())
            .filter(|def_id| tcx.def_kind(*def_id) == DefKind::AssocTy)
            .map(written)
            .collect();
        pending.push(ty);
        let mut visited = HashSet::new();
        while let Some(ty) = pending.pop() {
            for part in ty.walk().filter_map(|arg| arg.as_type()) {
                if self.ghost_content(part).is_some() {
                    return true;
                }
                match part.kind() {
                    mir_ty::TyKind::Adt(adt, _) if visited.insert(adt.did()) => {
                        pending.extend(adt.all_fields().map(|field| written(field.did)));
                    }
                    mir_ty::TyKind::FnDef(def_id, _) if visited.insert(*def_id) => {
                        let sig = tcx.fn_sig(*def_id).instantiate_identity();
                        pending.push(sig.skip_binder().output());
                    }
                    _ => {}
                }
            }
        }
        false
    }

    /// Whether a type in `ty` may hold itself through a `&mut`, as `enum L { Nil, Cons(&mut L) }`.
    pub fn may_hold_own_borrow(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.any_part(ty, |part| {
            self.final_value_ty(part)
                .is_some_and(|borrowed| self.any_part(borrowed, |inner| inner == part))
        })
    }

    /// The type a `&mut` or its model borrows.
    fn mutably_borrowed_ty(&self, ty: mir_ty::Ty<'tcx>) -> Option<mir_ty::Ty<'tcx>> {
        match ty.kind() {
            mir_ty::TyKind::Ref(_, borrowed, mir_ty::Mutability::Mut) => Some(*borrowed),
            mir_ty::TyKind::Adt(adt, args) if Some(adt.did()) == self.def_ids.mut_model() => {
                Some(args.type_at(0))
            }
            _ => None,
        }
    }

    /// The type of the final value that `!` reads of a value of `ty` ([`Self::has_final_value`]).
    fn final_value_ty(&self, ty: mir_ty::Ty<'tcx>) -> Option<mir_ty::Ty<'tcx>> {
        match ty.kind() {
            mir_ty::TyKind::Adt(adt, args) if Some(adt.did()) == self.def_ids.final_model() => {
                Some(args.type_at(0))
            }
            _ => self.mutably_borrowed_ty(ty),
        }
    }

    /// The type that `ty` is the model of, where it is written so (`<T as Model>::Ty`), or `ty`.
    fn modelled_ty(&self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
        match ty.kind() {
            mir_ty::TyKind::Alias(_, alias) if Some(alias.def_id) == self.def_ids.model_ty() => {
                self.modelled_ty(alias.args.type_at(0))
            }
            _ => ty,
        }
    }

    /// Whether a value of `ty` may hold, as a `&mut` or in a ghost, the final value of a borrow
    /// that a refinement of a value of `payload` is assumed of. A type parameter may stand for a
    /// type that does, unless `payload`, and each place that a `&mut` in it borrows, itself holds a
    /// value of the parameter: no ghost keeps a value whose type holds itself through a `&mut`
    /// ([`Self::may_hold_own_borrow`]).
    ///
    /// That leaves the borrow of a part beside the parameter, as the `i64` of `(T, i64)`, whose
    /// ghost a `T` may keep. The call of `ghost!` ends the basic block while the borrow is open. A
    /// `&mut` enters the next block without a refinement on what it borrows, which requires the
    /// refinement to hold of every value there, so it says nothing of the borrow's final value.
    pub fn may_hold_final_value_of(&self, ty: mir_ty::Ty<'tcx>, payload: mir_ty::Ty<'tcx>) -> bool {
        let holds = |place, held| {
            let held = self.modelled_ty(held);
            self.any_part(place, |part| self.modelled_ty(part) == held)
        };
        self.any_part(ty, |part| match part.kind() {
            mir_ty::TyKind::Dynamic(..) => true,
            mir_ty::TyKind::Param(_) | mir_ty::TyKind::Alias(..) => {
                let borrowed_without = |inner| {
                    self.final_value_ty(inner)
                        .is_some_and(|borrowed| !holds(borrowed, part))
                };
                !holds(payload, part) || self.any_part(payload, borrowed_without)
            }
            _ => self.has_final_value(part),
        })
    }

    /// Whether `found` holds of `ty`, of the type of a value in it or of one in their models, a type
    /// parameter and an associated type of one standing for themselves alone. The answer is yes as
    /// well where there are too many types to look at.
    fn any_part(&self, ty: mir_ty::Ty<'tcx>, found: impl Fn(mir_ty::Ty<'tcx>) -> bool) -> bool {
        self.find_part(ty, found).unwrap_or(true)
    }

    /// [`Self::any_part`], with `None` where there are more than [`analyze::MAX_REACHED_TYS`] types,
    /// as those of a polymorphically recursive type.
    fn find_part(
        &self,
        ty: mir_ty::Ty<'tcx>,
        found: impl Fn(mir_ty::Ty<'tcx>) -> bool,
    ) -> Option<bool> {
        let mut visited = HashSet::new();
        let mut pending = vec![ty];
        while let Some(ty) = pending.pop() {
            if !visited.insert(ty) || matches!(ty.kind(), mir_ty::TyKind::RawPtr(..)) {
                continue;
            }
            // The model is what the logic has, whatever its own model is.
            for ty in [ty, self.resolve_model_ty(ty)] {
                if found(ty) {
                    return Some(true);
                }
                pending.extend(analyze::held_tys(self.tcx, self.typing_env, ty));
            }
            if visited.len() > analyze::MAX_REACHED_TYS {
                return None;
            }
        }
        Some(false)
    }

    /// The parts of a value of `ty` that a specification does not take as resolved when the value
    /// is dropped: its ghosts, and all of it when the drop runs a destructor of the crate, whose
    /// effect a specification does not see (README, destructors).
    pub fn unresolved_by_drop(&self, ty: mir_ty::Ty<'tcx>) -> Vec<rty::PartPath> {
        if analyze::drop_runs_local_destructor(self.tcx, self.typing_env, ty) {
            return vec![rty::PartPath::new()];
        }
        self.ghost_parts(ty)
    }

    /// The types of the parts whose resolutions make up that of a value of `ty`, in the order of
    /// [`rty::Type::resolution`]; `None` where the logic does not have the value as Rust does.
    pub fn resolved_part_tys(&self, ty: mir_ty::Ty<'tcx>) -> Option<Vec<mir_ty::Ty<'tcx>>> {
        match ty.kind() {
            mir_ty::TyKind::Closure(_, args) => {
                let captures = args.as_closure().upvar_tys();
                self.is_tuple_of(ty, captures).then(|| captures.to_vec())
            }
            mir_ty::TyKind::Adt(adt, args) if adt.is_enum() => {
                let symbol = refine::datatype_symbol(self.tcx, adt.did());
                let arg_sorts = args.types().map(|arg| self.build(arg).to_sort()).collect();
                (self.build(ty).to_sort() == chc::Sort::datatype(symbol, arg_sorts))
                    .then(|| analyze::adt_field_tys(self.tcx, self.typing_env, *adt, args))
            }
            _ => self.tuple_fields(ty),
        }
    }

    /// Builds the type of `thrust_models::model::BitVec<WIDTH, SIGNED>` from its generic `args`.
    /// The width of the model type `UIntN<BITS>` or `IntN<BITS>`.
    fn uint_n_width(&self, args: mir_ty::GenericArgsRef<'tcx>) -> u32 {
        let width = args
            .const_at(0)
            .try_to_target_usize(self.tcx)
            .expect("the width of UIntN or IntN must be a known constant");
        width.try_into().unwrap()
    }

    fn build_bit_vec(&self, args: mir_ty::GenericArgsRef<'tcx>) -> rty::BitVecType {
        let width = args
            .const_at(0)
            .try_to_target_usize(self.tcx)
            .expect("BitVec width must be a known constant");
        let signed = args
            .const_at(1)
            .try_to_value()
            .and_then(|value| value.try_to_bool())
            .expect("BitVec signedness must be a known constant");
        rty::BitVecType {
            width: width.try_into().unwrap(),
            signed,
        }
    }

    fn model_adt<M: TyMode<'tcx>>(
        &self,
        m: &mut M,
        adt: &mir_ty::AdtDef<'tcx>,
        args: &'tcx mir_ty::List<mir_ty::GenericArg<'tcx>>,
    ) -> Option<rty::Type<M::Var>> {
        if Some(adt.did()) == self.def_ids.int_model() {
            return Some(rty::Type::int());
        }
        if Some(adt.did()) == self.def_ids.dyn_model() {
            return Some(rty::Type::opaque());
        }
        if Some(adt.did()) == self.def_ids.uint_model() {
            return Some(rty::Type::uint());
        }
        if Some(adt.did()) == self.def_ids.uint_n_model() {
            return Some(rty::Type::uint_of_width(self.uint_n_width(args)));
        }
        if Some(adt.did()) == self.def_ids.int_n_model() {
            return Some(rty::Type::int_of_width(self.uint_n_width(args)));
        }

        if Some(adt.did()) == self.def_ids.bit_vec_model() {
            return Some(rty::Type::BitVec(self.build_bit_vec(args)));
        }

        if Some(adt.did()) == self.def_ids.mut_model() {
            let elem_ty = self.build_in(m, args.type_at(0));
            return Some(rty::PointerType::mut_to_refined(elem_ty).into());
        }

        // The value itself: what tells it from a current value is its type alone.
        if Some(adt.did()) == self.def_ids.final_model() {
            return Some(self.build_ty_in(m, args.type_at(0)));
        }

        if Some(adt.did()) == self.def_ids.box_model() {
            let elem_ty = self.build_ty_in(m, args.type_at(0));
            return Some(rty::PointerType::own(elem_ty).into());
        }

        if Some(adt.did()) == self.def_ids.shared_model() {
            let elem_ty = self.build_ty_in(m, args.type_at(0));
            return Some(rty::PointerType::immut_to(elem_ty).into());
        }

        if Some(adt.did()) == self.def_ids.seq_model() {
            let elem_ty = self.build_ty_in(m, args.type_at(0));
            return Some(seq_model_type(elem_ty));
        }

        if Some(adt.did()) == self.def_ids.array_model() {
            use mir_ty::TypeVisitableExt as _;
            // Over the parameter, arrays that agree at every value of it are equal, and a predicate
            // says the same of both. At an instance they may differ at an index that is no value of
            // the type (`-1`, for `usize`).
            if args.type_at(0).has_non_region_param() {
                self.tcx.dcx().span_fatal(
                    self.tcx.def_span(self.owner_fn_id),
                    "thrust: a model `Array` indexed by a type parameter is not supported: arrays \
                     that agree at every value of the parameter would be equal, also at a type \
                     whose model has other values",
                );
            }
            let idx_ty = self.build_ty_in(m, args.type_at(0));
            let elem_ty = self.build_ty_in(m, args.type_at(1));
            return Some(rty::ArrayType::new(idx_ty, elem_ty).into());
        }

        if Some(adt.did()) == self.def_ids.closure_model() {
            let tupled_upvars_ty = args.type_at(0);
            return Some(self.build_ty_in(m, tupled_upvars_ty));
        }

        // TODO: keep this in step with `impl<T: Model> Model for Ghost<T>` in std.rs, which
        // resolves a `Ghost<T>` to its content as well, and with `spec_value_view` in
        // `analyze::annot_fn`, which compares a `pre!`/`post!` argument's type the same way (it
        // also follows the `Box` and `Closure<F>` cases above).
        //
        // Which of the two applies is not evident from the source: a concrete `Ghost<i64>`
        // normalizes and never reaches here, while a generic one does, because
        // `resolve_model_ty` either fails to normalize it or discards the partly normalized
        // result. See that impl for why it cannot be a fixed point like the models above.
        if Some(adt.did()) == self.def_ids.ghost_model() {
            let content_ty = args.type_at(0);
            return Some(self.build_ty_in(m, content_ty));
        }

        None
    }

    /// The type of a tuple element or struct field, boxed (elaboration: all fields are boxed).
    fn field_type<M: TyMode<'tcx>>(
        &self,
        m: &mut M,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::PointerType<M::Var> {
        rty::PointerType::own_refined(self.build_in(m, ty))
    }

    pub fn build(&self, ty: mir_ty::Ty<'tcx>) -> rty::RefinedType<rty::Closed> {
        rty::RefinedType::unrefined(self.build_ty(ty))
    }

    /// The `<A1-A2-...>` suffix of a symbol that stands for an item at the generic arguments
    /// `args`, empty when there are none. The arguments are named as Rust types rather than by
    /// their sorts, which many types share (every integer width, `&T` and `Box<T>`, structs with
    /// the same fields), so that the item at two types is two symbols. A type parameter is named
    /// by its sort, which is its own, and a projection that does not normalize by its associated
    /// item and arguments.
    pub fn generic_args_symbol(&self, args: mir_ty::GenericArgsRef<'tcx>) -> String {
        let names: Vec<String> = args
            .iter()
            .filter_map(|arg| match arg.kind() {
                mir_ty::GenericArgKind::Type(ty) => Some(self.type_symbol(ty)),
                mir_ty::GenericArgKind::Const(ct) => Some(self.const_symbol(ct)),
                mir_ty::GenericArgKind::Lifetime(_) => None,
            })
            .collect();
        if names.is_empty() {
            return String::new();
        }
        format!("<{}>", names.join("-"))
    }

    fn type_symbol(&self, ty: mir_ty::Ty<'tcx>) -> String {
        use mir_ty::TyKind;

        let tcx = self.tcx;
        match ty.kind() {
            TyKind::Param(_) => chc::format_context::format_sort_symbol(&self.build(ty).to_sort()),
            TyKind::Alias(_, alias) => {
                let normalized = tcx
                    .try_normalize_erasing_regions(self.typing_env, ty)
                    .unwrap_or(ty);
                if normalized != ty {
                    return self.type_symbol(normalized);
                }
                format!(
                    "{}{}",
                    refine::stable_def_id_symbol(tcx, alias.def_id, "assoc"),
                    self.generic_args_symbol(alias.args)
                )
            }
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => {
                ty.to_string()
            }
            TyKind::Str => "str".to_owned(),
            TyKind::Never => "Never".to_owned(),
            TyKind::Ref(_, elem, mutbl) => {
                let name = match mutbl {
                    Mutability::Not => "Ref",
                    Mutability::Mut => "RefMut",
                };
                format!("{name}<{}>", self.type_symbol(*elem))
            }
            TyKind::RawPtr(elem, mutbl) => {
                let name = match mutbl {
                    Mutability::Not => "Ptr",
                    Mutability::Mut => "PtrMut",
                };
                format!("{name}<{}>", self.type_symbol(*elem))
            }
            TyKind::Tuple(tys) => {
                let args = tcx.mk_args_from_iter(tys.iter().map(mir_ty::GenericArg::from));
                format!("Tuple{}", self.generic_args_symbol(args))
            }
            TyKind::Slice(elem) => format!("Slice<{}>", self.type_symbol(*elem)),
            TyKind::Array(elem, len) => {
                format!(
                    "Array<{}-{}>",
                    self.type_symbol(*elem),
                    self.const_symbol(*len)
                )
            }
            TyKind::Adt(adt, args) => format!(
                "{}{}",
                refine::datatype_symbol(tcx, adt.did()),
                self.generic_args_symbol(args)
            ),
            TyKind::FnDef(def_id, args) => format!(
                "{}{}",
                refine::stable_def_id_symbol(tcx, *def_id, "fn"),
                self.generic_args_symbol(args)
            ),
            TyKind::Closure(def_id, args) => format!(
                "{}{}",
                refine::stable_def_id_symbol(tcx, *def_id, "closure"),
                self.generic_args_symbol(tcx.mk_args(args.as_closure().parent_args()))
            ),
            _ => {
                use std::hash::{Hash as _, Hasher as _};
                let mut hasher = std::hash::DefaultHasher::new();
                format!("{ty:?}").hash(&mut hasher);
                format!("Ty{:016x}", hasher.finish())
            }
        }
    }

    /// A const argument: a const parameter by the def path hash of its declaration, so that the
    /// parameters of two items are two names, and any other const by its text, readable, with a
    /// hash of the full text, which tells apart texts that differ only in characters a symbol
    /// cannot hold (`'+'` and `'-'`).
    fn const_symbol(&self, ct: mir_ty::Const<'tcx>) -> String {
        let mir_ty::ConstKind::Param(param) = ct.kind() else {
            use std::hash::{Hash as _, Hasher as _};
            let text = ct.to_string();
            let mut hasher = std::hash::DefaultHasher::new();
            text.hash(&mut hasher);
            return format!("{}_{:016x}", symbol_chars(&text), hasher.finish());
        };
        let generics = self.tcx.generics_of(self.owner_fn_id);
        let def_id = generics.param_at(param.index as usize, self.tcx).def_id;
        refine::stable_def_id_symbol(self.tcx, def_id, "const")
    }

    fn build_ty(&self, ty: mir_ty::Ty<'tcx>) -> rty::Type<rty::Closed> {
        self.build_ty_in(&mut Unrefined::default(), ty)
    }

    fn build_in<M: TyMode<'tcx>>(
        &self,
        m: &mut M,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::RefinedType<M::Var> {
        rty::RefinedType::unrefined(self.build_ty_in(m, ty))
    }

    /// The length `len` of an array type.
    fn array_len(&self, len: mir_ty::Const<'tcx>) -> Option<rty::ArrayLen> {
        let Some(unknown) = &self.unknown_lengths else {
            return len.try_to_target_usize(self.tcx).map(rty::ArrayLen::Known);
        };
        if let Some(kept) = &self.kept_lengths {
            kept.borrow_mut().met_array = true;
        }
        let len = analyze::normalize(self.tcx, self.typing_env, len);
        if let Some(len) = len.try_to_target_usize(self.tcx) {
            return Some(rty::ArrayLen::Known(len));
        }
        let mut vars = self.length_vars.borrow_mut();
        let var = *vars
            .entry((self.owner_fn_id, len))
            .or_insert_with(|| self.system.borrow_mut().new_user_quantified_var());
        let mut unknown = unknown.borrow_mut();
        if !unknown.contains(&(len, var)) {
            unknown.push((len, var));
        }
        Some(rty::ArrayLen::Unknown(var))
    }

    /// The const arguments in `args`, by name.
    fn const_arg_names(&self, args: mir_ty::GenericArgsRef<'tcx>) -> Vec<String> {
        args.consts()
            .map(|ct| self.const_symbol(analyze::normalize(self.tcx, self.typing_env, ct)))
            .collect()
    }

    /// Records the payloads of the enum type `ty`, `def` at `args`, for [`ArrayLengthTypes`].
    fn keep_enum_payloads(
        &self,
        kept: &RefCell<KeptLengths<'tcx>>,
        ty: mir_ty::Ty<'tcx>,
        def: mir_ty::AdtDef<'tcx>,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) {
        {
            let mut kept = kept.borrow_mut();
            if kept.enums.contains(&ty) {
                return;
            }
            kept.enclosing_sizes.push(ty.walk().count());
            // A type that recurs at ever larger arguments has no last instance.
            let growing = kept.enclosing_sizes.windows(2).filter(|w| w[0] <= w[1]);
            if growing.count() > rty::ENUM_NESTING_LIMIT {
                kept.enclosing_sizes.pop();
                kept.payloads.set_incomplete();
                return;
            }
            kept.enums.insert(ty);
        }
        let field_tys = def
            .variants()
            .iter()
            .map(|variant| {
                let fields = variant.fields.iter();
                fields
                    .map(|field| self.build_ty(field.ty(self.tcx, args)))
                    .collect()
            })
            .collect();
        let arg_tys = args.types().map(|ty| self.build(ty)).collect();
        let symbol = refine::datatype_symbol(self.tcx, def.did());
        let mut kept = kept.borrow_mut();
        kept.enclosing_sizes.pop();
        let enum_ty =
            rty::EnumType::new(symbol, arg_tys).with_const_args(self.const_arg_names(args));
        kept.payloads.insert(enum_ty, field_tys);
    }

    /// `X` when `ty` is `<X as Model>::Ty`, and the model where `X` is a trait object, which is opaque
    /// by itself, also one that has a model.
    fn type_modelled_by(&self, ty: mir_ty::Ty<'tcx>) -> Option<mir_ty::Ty<'tcx>> {
        let mir_ty::TyKind::Alias(mir_ty::AliasTyKind::Projection, alias) = ty.kind() else {
            return None;
        };
        let modelled = (Some(alias.def_id) == self.def_ids.model_ty()).then(|| alias.self_ty())?;
        Some(if modelled.is_trait() {
            self.resolve_model_ty(modelled)
        } else {
            modelled
        })
    }

    /// `ty` with `X` in place of each `<X as Model>::Ty` in it.
    fn over_modelled_types(&self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
        use mir_ty::TypeFoldable as _;
        ty.fold_with(&mut mir_ty::BottomUpFolder {
            tcx: self.tcx,
            ty_op: |ty| self.type_modelled_by(ty).unwrap_or(ty),
            lt_op: |lt| lt,
            ct_op: |ct| ct,
        })
    }

    /// The model of `ty` as its impl of `Model` writes it, not normalized: `<X as Model>::Ty` of a
    /// part `X` still says which arrays are in `X`. The normalized model when no impl is found, and
    /// where the lengths of `ty` are not known of a value of a run
    /// ([`ArrayLengthTypes::of_run_values`]).
    fn written_model(
        &self,
        kept: &RefCell<KeptLengths<'tcx>>,
        ty: mir_ty::Ty<'tcx>,
    ) -> mir_ty::Ty<'tcx> {
        let Some(model_ty) = self.def_ids.model_ty() else {
            return self.resolve_model_ty(ty);
        };
        let of_run_values = kept.borrow().of_run_values;
        let args = self.tcx.mk_args(&[ty.into()]);
        [self.typing_env, self.params_are_models(model_ty, ty)]
            .into_iter()
            .find_map(|typing_env| {
                let owner = self.owner_fn_id;
                analyze::assoc_ty_in_impl(self.tcx, typing_env, model_ty, args, owner)
            })
            .filter(|(impl_, model)| {
                !of_run_values || self.is_modelled_by_values(ty, *impl_, *model)
            })
            .map(|(_, model)| self.replace_closure_model(model))
            .unwrap_or_else(|| self.resolve_model_ty(ty))
    }

    /// Whether the parts of `model`, the model that `impl_` writes for `ty`, are the models of values in
    /// a value of `ty`: the model is the type itself, with its fields, or `std.rs` writes it, whose
    /// specs say so. A ghost is made of any value, and nothing relates a value to a model of another
    /// type that a crate writes for it, whether the type is its own or one of another crate.
    fn is_modelled_by_values(
        &self,
        ty: mir_ty::Ty<'tcx>,
        impl_: DefId,
        model: mir_ty::Ty<'tcx>,
    ) -> bool {
        let is_itself = match (ty.kind(), model.kind()) {
            (mir_ty::TyKind::Adt(def, _), mir_ty::TyKind::Adt(model, _)) => def == model,
            _ => false,
        };
        let is_of_std = || {
            impl_
                .as_local()
                .is_some_and(|impl_| analyze::is_injected_std(self.tcx, impl_))
        };
        is_itself || (is_of_std() && self.ghost_content(ty).is_none())
    }

    /// Builds `ty`, taking from `m` the parts where an unrefined type and a template differ.
    fn build_ty_in<M: TyMode<'tcx>>(&self, m: &mut M, ty: mir_ty::Ty<'tcx>) -> rty::Type<M::Var> {
        if self.kept_lengths.is_some() {
            if let Some(ty) = self.type_modelled_by(ty) {
                return self.build_ty_in(m, ty);
            }
            if let mir_ty::TyKind::Alias(mir_ty::AliasTyKind::Projection, _) = ty.kind() {
                let normalized = analyze::normalize(self.tcx, self.typing_env, ty);
                if normalized != ty {
                    return self.build_ty_in(m, normalized);
                }
            }
        }
        // An integer keeps its width, which its model `Int` or `UInt` does not have. A `char` is
        // its code point.
        if ty.is_char() {
            return rty::Type::char();
        }
        if ty.is_integral() {
            let width = ty.primitive_size(self.tcx).bits() as u32;
            // For [`ArrayLengthTypes`] only a width that is used, so that a type and its model are
            // alike where they have the same facts.
            let says_nothing = rty::check_overflow_mode() == rty::IntRange::Off;
            let width = (!(self.kept_lengths.is_some() && says_nothing)).then_some(width);
            return if ty.is_signed() {
                rty::Type::Int(width)
            } else {
                rty::Type::UInt(width)
            };
        }
        // A trait object is opaque whatever `Model` impl it has: its value is never read.
        if ty.is_trait() {
            return rty::Type::opaque();
        }
        // A closure type at the top of `ty`, or the element of an array (its arm below recurses
        // on the element first), reaches here: `resolve_model_ty` below folds every other closure
        // inside a type into `Closure<upvars>` before the arms recurse.
        if let mir_ty::TyKind::Closure(..) = ty.kind() {
            if let Some(ty) = m.closure(self, ty) {
                return ty;
            }
        }
        // An array keeps its length, which its model `Seq` does not have.
        if let mir_ty::TyKind::Array(elem_ty, len) = ty.kind() {
            let elem_ty = self.build_ty_in(m, *elem_ty);
            return array_model_type(elem_ty, m.array_len(self, *len));
        }
        // So does an array behind a reference or in a box, whose model would replace the array by
        // the array's.
        let refers_to_array = match ty.kind() {
            mir_ty::TyKind::Ref(_, elem, _) => elem.is_array(),
            _ => ty.is_box() && ty.boxed_ty().is_some_and(|elem| elem.is_array()),
        };
        let ty = if refers_to_array {
            ty
        } else if let Some(kept) = &self.kept_lengths {
            let model = self.written_model(kept, ty);
            if let mir_ty::TyKind::Alias(..) = model.kind() {
                if model != ty {
                    return self.build_ty_in(m, model);
                }
            }
            self.over_modelled_types(model)
        } else {
            self.resolve_model_ty(ty)
        };
        match ty.kind() {
            mir_ty::TyKind::Bool => rty::Type::bool(),
            mir_ty::TyKind::Str => rty::Type::string(),
            mir_ty::TyKind::RawPtr(..) | mir_ty::TyKind::Dynamic(..) => rty::Type::opaque(),
            mir_ty::TyKind::Ref(_, elem_ty, mir_ty::Mutability::Not) => {
                let elem_ty = self.build_in(m, *elem_ty);
                rty::PointerType::immut_to_refined(elem_ty).into()
            }
            mir_ty::TyKind::Ref(_, elem_ty, mir_ty::Mutability::Mut) => {
                let elem_ty = self.build_in(m, *elem_ty);
                rty::PointerType::mut_to_refined(elem_ty).into()
            }
            mir_ty::TyKind::Tuple(ts) => {
                // elaboration: all fields are boxed
                let elems = ts.iter().map(|ty| self.field_type(m, ty).into()).collect();
                rty::TupleType::new(elems).into()
            }
            mir_ty::TyKind::Never => rty::Type::never(),
            mir_ty::TyKind::Param(_) => m.unresolved(self, ty),
            mir_ty::TyKind::FnPtr(sig_tys, hdr) => {
                // TODO: justification for skip_binder
                let sig = sig_tys.with(*hdr).skip_binder();
                m.fn_ptr(self, sig)
            }
            mir_ty::TyKind::Slice(elem_ty) => {
                let elem_ty = self.build_ty_in(m, *elem_ty);
                seq_model_type(elem_ty)
            }
            mir_ty::TyKind::Adt(def, params) => {
                if let Some(model_ty) = self.model_adt(m, def, params) {
                    return model_ty;
                }
                // Treat Box and Vec as opaque types to avoid traversing internal structure
                if Some(def.did()) == self.def_ids.box_() {
                    let elem_ty = self.build_ty_in(m, params.type_at(0));
                    return rty::PointerType::own(elem_ty).into();
                }
                if Some(def.did()) == self.def_ids.vec() {
                    let elem_ty = self.build_ty_in(m, params.type_at(0));
                    return seq_model_type(elem_ty);
                }
                if Some(def.did()) == self.def_ids.slice_iter()
                    || Some(def.did()) == self.def_ids.vec_into_iter()
                {
                    let elem_ty = self.build_ty_in(m, iterated_elem_ty(ty, params));
                    return seq_iter_model_type(seq_model_type(elem_ty));
                }
                if Some(def.did()) == self.def_ids.slice_iter_mut() {
                    let elem_ty = self.build_ty_in(m, iterated_elem_ty(ty, params));
                    return mut_seq_iter_model_type(seq_model_type(elem_ty));
                }
                if def.is_enum() {
                    let sym = refine::datatype_symbol(self.tcx, def.did());
                    if rty::check_overflow_mode() != rty::IntRange::Off
                        || self.kept_lengths.is_some()
                    {
                        self.register_enum_def(def.did());
                    }
                    if let Some(kept) = &self.kept_lengths {
                        self.keep_enum_payloads(kept, ty, *def, params);
                    }
                    let args: IndexVec<_, _> =
                        params.types().map(|ty| m.enum_arg(self, ty)).collect();
                    let enum_ty = rty::EnumType::new(sym, args);
                    if self.kept_lengths.is_some() {
                        let const_args = self.const_arg_names(params);
                        return enum_ty.with_const_args(const_args).into();
                    }
                    enum_ty.into()
                } else if def.is_struct() {
                    if let Some(model) = self.std_struct_model(*def, params) {
                        return self.build_ty_in(m, model);
                    }
                    // A struct is the tuple of its fields.
                    if self.structs_in_progress.borrow().contains(&ty) {
                        return m.unsupported(self, ty);
                    }
                    self.structs_in_progress.borrow_mut().push(ty);
                    let elem_tys = def
                        .all_fields()
                        .map(|field| {
                            let ty = field.ty(self.tcx, params);
                            // elaboration: all fields are boxed
                            self.field_type(m, ty).into()
                        })
                        .collect();
                    self.structs_in_progress.borrow_mut().pop();
                    rty::TupleType::new(elem_tys).into()
                } else {
                    m.unsupported(self, ty)
                }
            }
            mir_ty::TyKind::Alias(mir_ty::AliasTyKind::Projection, alias) => {
                if let Some(model_ty_def_id) = self.def_ids.model_ty() {
                    let arg_ty = alias.args.type_at(0);

                    if alias.def_id == model_ty_def_id
                        && (matches!(
                            arg_ty.kind(),
                            mir_ty::TyKind::Param(_) | mir_ty::TyKind::Alias(..)
                        ))
                    {
                        tracing::debug!(
                            "expanding projection to thrust_models::Model::Ty for {arg_ty:?}."
                        );
                        return self.build_ty_in(m, arg_ty);
                    }
                }

                m.unresolved(self, ty)
            }
            // The model of a `char` is itself (`impl Model for char`).
            mir_ty::TyKind::Char => rty::Type::char(),
            _ => m.unsupported(self, ty),
        }
    }

    pub fn build_basic_block<I>(
        &mut self,
        body: &rustc_middle::mir::Body<'tcx>,
        live_locals: I,
        ret_ty: mir_ty::Ty<'tcx>,
    ) -> BasicBlockType
    where
        I: IntoIterator<Item = (Local, mir_ty::TypeAndMut<'tcx>)>,
    {
        struct FakeRegistry;
        impl TemplateRegistry for FakeRegistry {
            fn register_template<V: chc::Var>(
                &mut self,
                _tmpl: rty::Template<V>,
            ) -> rty::RefinedType<V> {
                panic!("unexpected template registration")
            }
        }
        self.for_template(&mut FakeRegistry)
            .build_basic_block_with_precondition(
                body,
                live_locals.into_iter().collect(),
                ret_ty,
                Some(rty::Refinement::top()),
            )
    }

    pub fn for_template<'a, R>(
        &self,
        registry: &'a mut R,
    ) -> TemplateTypeBuilder<'tcx, 'a, R, EmptyTemplateScope> {
        TemplateTypeBuilder {
            inner: self.clone(),
            registry,
            scope: Default::default(),
        }
    }

    pub fn for_function_template<'a, R>(
        &self,
        registry: &'a mut R,
        sig: mir_ty::FnSig<'tcx>,
    ) -> FunctionTemplateTypeBuilder<'tcx, 'a, R> {
        let abi = match sig.abi {
            rustc_abi::ExternAbi::Rust => rty::FunctionAbi::Rust,
            rustc_abi::ExternAbi::RustCall => rty::FunctionAbi::RustCall,
            _ => unimplemented!("unsupported function ABI: {:?}", sig.abi),
        };
        FunctionTemplateTypeBuilder {
            inner: self.clone(),
            registry,
            param_tys: sig
                .inputs()
                .iter()
                .map(|ty| mir_ty::TypeAndMut {
                    ty: *ty,
                    mutbl: Mutability::Not,
                })
                .collect(),
            ret_ty: sig.output(),
            param_rtys: Default::default(),
            param_refinement: None,
            ret_rty: None,
            abi,
        }
    }

    /// Extracts the [`ClosureTraitCall`] of a `Fn` / `FnMut` / `FnOnce` trait predicate
    /// whose `Self` type matches `param_ty`. Returns `None` otherwise.
    ///
    /// The first parameter is the closure value (wrapped in a `&` / `&mut` pointer
    /// for `Fn` / `FnMut`, or owned for `FnOnce`), followed by the logical arguments
    /// as a single tuple matching the call-site shape produced by
    /// `<F as Fn<(A,)>>::call(...)`.
    #[tracing::instrument(skip(self))]
    fn closure_trait_call(
        &self,
        param_ty: mir_ty::ParamTy,
        pred: mir_ty::TraitPredicate<'tcx>,
    ) -> Option<ClosureTraitCall> {
        let trait_ref = pred.trait_ref;
        if trait_ref.self_ty() != param_ty.to_ty(self.tcx) {
            return None;
        }
        // Reject non-`Fn`/`FnMut`/`FnOnce` predicates (e.g. `Sized`) before building any type,
        // so that a `ParamTy` the current TypeBuilder cannot translate is never built here.
        use mir_ty::ClosureKind::*;
        let closure_kind = self.tcx.fn_trait_kind_from_def_id(trait_ref.def_id)?;
        tracing::debug!(?trait_ref.args);

        let receiver_type = self.build_ty(trait_ref.args.type_at(0));
        let receiver_type = match closure_kind {
            Fn => rty::PointerType::immut_to(receiver_type).into(),
            FnMut => rty::PointerType::mut_to(receiver_type).into(),
            FnOnce => receiver_type,
        };

        let mir_ty::Tuple(other_params) = trait_ref.args.type_at(1).kind() else {
            panic!("Closure should have at least one argument.")
        };

        let other_params = other_params.iter().map(|ty| self.build(ty).vacuous());
        let params = std::iter::once(rty::RefinedType::unrefined(receiver_type.vacuous()))
            .chain(other_params)
            .collect();

        tracing::debug!("found the signature for closure trait: {params:#?}");
        Some(ClosureTraitCall {
            params,
            kind: closure_kind,
        })
    }

    /// Extracts the return type refinement for `<F as FnOnce>::Output` projection
    /// where `F = param_ty`. Returns `None` otherwise.
    #[tracing::instrument(skip(self))]
    fn closure_trait_ret(
        &self,
        param_ty: mir_ty::ParamTy,
        pred: mir_ty::ProjectionPredicate<'tcx>,
    ) -> Option<rty::RefinedType<rty::FunctionParamIdx>> {
        let projection = pred.projection_term;
        if projection.def_id != self.tcx.lang_items().fn_once_output()?
            || projection.args.type_at(0) != param_ty.to_ty(self.tcx)
        {
            return None;
        }

        let ret_ty = self.build(pred.term.expect_type()).vacuous();
        tracing::debug!(?ret_ty);
        Some(ret_ty)
    }

    /// The `Fn`, `FnMut` or `FnOnce` bound of the closure type parameter `param_ty` in the function
    /// this analysis runs for, and the `FnOnce::Output` projection it states.
    ///
    /// The bound is read from the function's parameter environment, where rustc has collected its
    /// own `where` clauses, those of the enclosing impl and the supertraits of each, and has
    /// normalized them. When several bound the parameter, the most specific trait is the one its
    /// calls go through.
    pub fn closure_param_bound(
        &self,
        param_ty: mir_ty::ParamTy,
    ) -> Option<(
        mir_ty::PolyTraitPredicate<'tcx>,
        mir_ty::PolyProjectionPredicate<'tcx>,
    )> {
        let param_env = self.tcx.param_env(self.owner_fn_id);
        let (_, call) = analyze::closure_param_bound(self.tcx, param_env, param_ty)?;
        let param = param_ty.to_ty(self.tcx);
        let output = param_env
            .caller_bounds()
            .iter()
            .filter_map(|clause| clause.as_projection_clause())
            .find(|pred| {
                let projection = pred.skip_binder().projection_term;
                Some(projection.def_id) == self.tcx.lang_items().fn_once_output()
                    && projection.args.type_at(0) == param
            })?;
        Some((call, output))
    }

    /// The resolution of a value of the closure type parameter `param_ty` that is dropped:
    /// Creusot's `resolve` at a type parameter (`is_resolve_trivial` in
    /// `creusot/src/backend/resolve.rs`), an opaque predicate. A generic body assumes it where it
    /// drops such a value, and `post!` of a state held as a value states it of the call's final
    /// state; at a concrete closure both are the closure's own resolution. One symbol per
    /// parameter: unlike its contract, it does not depend on the bounds of the function.
    pub fn closure_resolve_pred(&self, param_ty: mir_ty::ParamTy) -> chc::ForallPred {
        let param = param_ty.to_ty(self.tcx);
        let sort = self.build(param).to_sort();
        let pred = refine::closure_resolve_forall_pred(
            self.tcx,
            self.param_def_id(&param_ty),
            self.generic_args_symbol(self.tcx.mk_args(&[param.into()])),
            vec![sort.clone()],
            vec![sort],
        );
        self.system.borrow_mut().register_forall_pred(pred.clone());
        pred
    }

    /// The contract of the closure type parameter `param_ty` of the function this analysis runs
    /// for, built from its `Fn`, `FnMut` or `FnOnce` bound there ([`Self::closure_param_bound`]);
    /// `None` when it has none. Its pre- and postcondition are registered with the
    /// [`chc::System`].
    ///
    /// Each function has a contract of its own: two functions of one impl may read the types of
    /// the bound differently, under their own `where` clauses, or bound the impl's parameter by
    /// different closure traits.
    pub fn closure_param_contract(&self, param_ty: mir_ty::ParamTy) -> Option<rty::FunctionType> {
        let (call, output) = self.closure_param_bound(param_ty)?;
        let ClosureTraitCall {
            mut params,
            kind: closure_kind,
        } = self.closure_trait_call(param_ty, call.skip_binder())?;
        let mut ret = self.closure_trait_ret(param_ty, output.skip_binder())?;

        let free = |idx| chc::Term::var(rty::RefinedTypeVar::Free(idx));
        let value = chc::Term::var(rty::RefinedTypeVar::Value);

        let args: Vec<_> = params
            .iter()
            .enumerate()
            .map(|(idx, _)| free(rty::FunctionParamIdx::from_usize(idx)))
            .collect();

        let type_args =
            self.generic_args_symbol(self.tcx.mk_args(&[param_ty.to_ty(self.tcx).into()]));
        let type_params = vec![self.build(param_ty.to_ty(self.tcx)).to_sort()];
        let mut params_sort: Vec<chc::Sort> = params.iter().map(|rty| rty.ty.to_sort()).collect();
        let ret_sort = ret.ty.to_sort();

        let mut pre_params_sort = params_sort.clone();
        pre_params_sort[0] = pre_upvars_sort(pre_params_sort[0].clone(), closure_kind);

        // The contract stands for the closure `param_ty` is instantiated with, so it is one
        // symbol per type parameter in each function. A callee's contract is translated
        // again in its caller, so it names the caller's symbols.
        let param_def_id = self.param_def_id(&param_ty);
        let pre_pred = refine::closure_pre_forall_pred(
            self.tcx,
            param_def_id,
            self.owner_fn_id,
            type_args.clone(),
            type_params.clone(),
            pre_params_sort,
        );
        self.system
            .borrow_mut()
            .register_forall_pred(pre_pred.clone());
        params_sort.push(ret_sort);
        let post_pred = refine::closure_post_forall_pred(
            self.tcx,
            param_def_id,
            self.owner_fn_id,
            type_args,
            type_params,
            params_sort,
        );
        self.system
            .borrow_mut()
            .register_forall_pred(post_pred.clone());

        params
            .iter_mut()
            .last()
            .expect("Closure should have at least one argument.")
            .extend_refinement({
                // This refinement rides on the closure's last parameter, so `value` names that
                // parameter here and `free(idx)` the earlier ones: a closure taking no logical
                // argument has its upvars in the `value` slot.
                let (args_front, _args_last) = args.split_at(args.len() - 1);
                let mut pre_args: Vec<_> =
                    [args_front, std::slice::from_ref(&value.clone())].concat();
                pre_args[0] = pre_upvars_term(pre_args[0].clone(), closure_kind);
                chc::Atom::new(pre_pred.into(), pre_args).into()
            });

        ret.extend_refinement(
            chc::Atom::new(post_pred.into(), [args, vec![value.clone()]].concat()).into(),
        );
        let ret = Box::new(ret);

        Some(rty::FunctionType {
            params,
            ret,
            abi: rty::FunctionAbi::RustCall,
        })
    }

    /// The type of a function whose precondition is `false`: its last parameter, or a unit
    /// parameter when it has none, is refined by `false`, and its result is unconstrained.
    pub fn build_unreachable_function_type(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
    ) -> rty::FunctionType {
        let sig = self
            .tcx
            .fn_sig(def_id)
            .instantiate(self.tcx, generic_args)
            .skip_binder();
        let mut params: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>> =
            sig.inputs()
                .iter()
                .map(|ty| self.build(*ty).vacuous())
                .collect();
        if params.is_empty() {
            params.push(rty::RefinedType::unrefined(rty::Type::unit()));
        }
        params
            .raw
            .last_mut()
            .unwrap()
            .refinement
            .push_conj(rty::Refinement::bottom());
        let ret = self.build(sig.output()).vacuous();
        rty::FunctionType::new(params, ret)
    }

    /// The contract of the trait method `def_id`, which has no specification or one that leaves the
    /// postcondition to its impls, called at `generic_args` that still name type parameters: it can
    /// be called with any arguments, and its result is related to them by a forall predicate, which
    /// `post!` names.
    pub fn build_unspecified_method_type(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
    ) -> rty::FunctionType {
        let sig = self
            .tcx
            .fn_sig(def_id)
            .instantiate(self.tcx, generic_args)
            .skip_binder();
        let mut params: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>> =
            sig.inputs()
                .iter()
                .map(|ty| self.build(*ty).vacuous())
                .collect();
        let mut ret = self.build(sig.output()).vacuous();

        let type_args = self.generic_args_symbol(generic_args);
        let type_params = generic_args
            .types()
            .map(|ty| self.build(ty).to_sort())
            .collect();
        let sorts = params
            .iter()
            .chain(std::iter::once(&ret))
            .map(|rty| rty.ty.to_sort())
            .collect();
        let post_pred = refine::trait_forall_pred(
            self.tcx,
            def_id,
            "q_method_post",
            self.owner_fn_id,
            type_args,
            type_params,
            sorts,
        );
        self.system
            .borrow_mut()
            .register_forall_pred(post_pred.clone());

        let args = params
            .indices()
            .map(|idx| chc::Term::var(rty::RefinedTypeVar::Free(idx)))
            .chain(std::iter::once(chc::Term::var(rty::RefinedTypeVar::Value)))
            .collect();
        ret.extend_refinement(chc::Atom::new(post_pred.into(), args).into());
        // A function type has at least one parameter, as `FunctionTemplateTypeBuilder` builds it.
        if params.is_empty() {
            params.push(self.build(self.tcx.types.unit).vacuous());
        }
        rty::FunctionType::new(params, ret)
    }
}

/// Templates registered in `registry`, whose predicates depend on the variables of `scope`.
struct Templated<'r, 's, R, S> {
    registry: &'r mut R,
    scope: &'s S,
}

impl<'tcx, R, S> TyMode<'tcx> for Templated<'_, '_, R, S>
where
    R: TemplateRegistry,
    S: TemplateScope,
{
    type Var = S::Var;

    fn fn_ptr(&mut self, b: &TypeBuilder<'tcx>, sig: mir_ty::FnSig<'tcx>) -> rty::Type<S::Var> {
        let ty = b.for_function_template(self.registry, sig).build();
        rty::Type::function(ty)
    }

    fn closure(
        &mut self,
        _b: &TypeBuilder<'tcx>,
        _ty: mir_ty::Ty<'tcx>,
    ) -> Option<rty::Type<S::Var>> {
        None
    }

    fn enum_arg(
        &mut self,
        b: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> rty::RefinedType<S::Var> {
        let mut parts = Vec::new();
        let value = chc::Term::var(rty::RefinedTypeVar::Value);
        b.parts_without_finals(ty, ty, value, &mut parts);
        let ty = self.unscoped_ty(b, ty);
        let tmpl = self.scope.build_template().build_of_parts(ty, parts);
        self.registry.register_template(tmpl)
    }
}

impl<'tcx, R, S> Templated<'_, '_, R, S>
where
    R: TemplateRegistry,
    S: TemplateScope,
{
    /// A refinement type of `ty` whose refinement is an unknown predicate.
    fn refined(&mut self, b: &TypeBuilder<'tcx>, ty: mir_ty::Ty<'tcx>) -> rty::RefinedType<S::Var> {
        let ty = self.unscoped_ty(b, ty);
        let tmpl = self.scope.build_template().build(ty);
        self.registry.register_template(tmpl)
    }

    fn unscoped_ty(&mut self, b: &TypeBuilder<'tcx>, ty: mir_ty::Ty<'tcx>) -> rty::Type<S::Var> {
        // TODO: consider building ty with scope
        let mut unscoped = Templated {
            registry: &mut *self.registry,
            scope: &EmptyTemplateScope,
        };
        b.build_ty_in(&mut unscoped, ty).vacuous()
    }
}

/// Translates [`mir_ty::Ty`] to [`rty::RefinedType`] using templates for unknown refinements.
///
/// [`rty::Template`] is a refinement type in the form of `{ T | P(x1, ..., xn) }` where `P` is a
/// predicate variable. When constructing a template, we need to know which variables can affect the
/// predicate of the template (dependencies, `x1, ..., xn`), and they are provided by the
/// [`TemplateScope`]. No variables are in scope by default and you can provide a scope using
/// [`TemplateTypeBuilder::with_scope`].
pub struct TemplateTypeBuilder<'tcx, 'a, R, S> {
    inner: TypeBuilder<'tcx>,
    // XXX: this can't be simply `R` because monomorphization instantiates types recursively
    registry: &'a mut R,
    scope: S,
}

impl<'tcx, 'a, R, S> TemplateTypeBuilder<'tcx, 'a, R, S> {
    pub fn with_scope<T>(self, scope: T) -> TemplateTypeBuilder<'tcx, 'a, R, T> {
        TemplateTypeBuilder {
            inner: self.inner,
            registry: self.registry,
            scope,
        }
    }
}

impl<'tcx, 'a, R, S> TemplateTypeBuilder<'tcx, 'a, R, S>
where
    R: TemplateRegistry,
    S: TemplateScope,
{
    pub fn build(&mut self, ty: mir_ty::Ty<'tcx>) -> rty::RefinedType<S::Var> {
        rty::RefinedType::unrefined(self.build_ty(ty))
    }

    fn build_ty(&mut self, ty: mir_ty::Ty<'tcx>) -> rty::Type<S::Var> {
        let mut mode = Templated {
            registry: &mut *self.registry,
            scope: &self.scope,
        };
        self.inner.build_ty_in(&mut mode, ty)
    }

    /// Builds a refinement type whose refinement is an unknown predicate.
    pub fn build_refined(&mut self, ty: mir_ty::Ty<'tcx>) -> rty::RefinedType<S::Var> {
        let mut mode = Templated {
            registry: &mut *self.registry,
            scope: &self.scope,
        };
        mode.refined(&self.inner, ty)
    }

    /// Builds the type of a type argument `ty` of an enum, whose refinement is an unknown
    /// predicate. The scope must hold no final value of a borrow of the argument
    /// ([`TypeBuilder::may_hold_final_value_of`]).
    pub fn build_enum_arg(&mut self, ty: mir_ty::Ty<'tcx>) -> rty::RefinedType<S::Var> {
        let mut mode = Templated {
            registry: &mut *self.registry,
            scope: &self.scope,
        };
        mode.enum_arg(&self.inner, ty)
    }

    fn build_basic_block_with_precondition(
        &mut self,
        body: &rustc_middle::mir::Body<'tcx>,
        mut live_locals: Vec<(Local, mir_ty::TypeAndMut<'tcx>)>,
        ret_ty: mir_ty::Ty<'tcx>,
        precondition: Option<rty::Refinement<rty::FunctionParamIdx>>,
    ) -> BasicBlockType {
        // this is necessary for local_def::Analyzer::elaborate_unused_args
        live_locals.sort_by_key(|(local, _)| *local);

        let mut locals = IndexVec::<rty::FunctionParamIdx, _>::new();
        let mut tys = Vec::new();
        for (local, ty) in live_locals {
            locals.push((local, ty.mutbl));
            tys.push(ty);
        }

        for arg in body.args_iter() {
            let decl = &body.local_decls[arg];
            tys.push(mir_ty::TypeAndMut {
                ty: decl.ty,
                mutbl: decl.mutability,
            });
        }

        let ty = FunctionTemplateTypeBuilder {
            inner: self.inner.clone(),
            registry: self.registry,
            param_tys: tys,
            ret_ty,
            param_rtys: Default::default(),
            param_refinement: precondition,
            // not generating pvar of BB post
            ret_rty: Some(self.inner.build(ret_ty).vacuous()),
            abi: Default::default(),
        }
        .build();
        BasicBlockType {
            captured_param_count: 0,
            ty,
            locals,
            outer_fn_param_count: body.arg_count,
            precondition_names: Default::default(),
        }
    }

    pub fn build_basic_block<I>(
        &mut self,
        body: &rustc_middle::mir::Body<'tcx>,
        live_locals: I,
        ret_ty: mir_ty::Ty<'tcx>,
    ) -> BasicBlockType
    where
        I: IntoIterator<Item = (Local, mir_ty::TypeAndMut<'tcx>)>,
    {
        self.build_basic_block_with_precondition(
            body,
            live_locals.into_iter().collect(),
            ret_ty,
            None,
        )
    }
}

/// A builder for function template types.
pub struct FunctionTemplateTypeBuilder<'tcx, 'a, R> {
    inner: TypeBuilder<'tcx>,
    registry: &'a mut R,
    param_tys: Vec<mir_ty::TypeAndMut<'tcx>>,
    ret_ty: mir_ty::Ty<'tcx>,
    param_refinement: Option<rty::Refinement<rty::FunctionParamIdx>>,
    param_rtys: HashMap<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
    ret_rty: Option<rty::RefinedType<rty::FunctionParamIdx>>,
    abi: rty::FunctionAbi,
}

impl<'tcx, 'a, R> FunctionTemplateTypeBuilder<'tcx, 'a, R> {
    pub fn param_refinement(
        &mut self,
        refinement: rty::Refinement<rty::FunctionParamIdx>,
    ) -> &mut Self {
        let rty::Refinement { existentials, body } = refinement;
        let refinement = rty::Refinement {
            existentials,
            body: body.map_var(|v| match v {
                rty::RefinedTypeVar::Free(idx) if idx.index() == self.param_tys.len() - 1 => {
                    rty::RefinedTypeVar::Value
                }
                v => v,
            }),
        };
        self.param_refinement = Some(refinement);
        self
    }

    pub fn ret_refinement(
        &mut self,
        refinement: rty::Refinement<rty::FunctionParamIdx>,
    ) -> &mut Self {
        let mut rty = self.inner.build(self.ret_ty).vacuous();
        rty.refinement.push_conj(refinement);
        self.ret_rty = Some(rty);
        self
    }

    fn reject_nested_final(
        &self,
        ty: mir_ty::Ty<'tcx>,
        steps: &[rty::TypePositionStep],
        refinement: &rty::Refinement<rty::FunctionParamIdx>,
    ) {
        let param_tys: Vec<_> = self.param_tys.iter().map(|param| param.ty).collect();
        self.inner
            .reject_nested_final(&param_tys, ty, steps, refinement);
    }

    /// Records a refinement to install at a [`rty::TypePosition`].
    ///
    /// The first step must be [`rty::TypePositionStep::Param`] or
    /// [`rty::TypePositionStep::Return`]; the remaining steps are forwarded to
    /// [`rty::RefinedType::install_refinement_at`].
    pub fn refinement_at(
        &mut self,
        position: &rty::TypePosition,
        refinement: rty::Refinement<rty::FunctionParamIdx>,
    ) -> &mut Self {
        let (first, rest) = match position.steps().split_first() {
            Some(pair) => pair,
            None => panic!("type position applied to a function type must not be empty"),
        };
        match first {
            rty::TypePositionStep::Param(idx) => {
                let param_ty = self.param_tys[idx.index()].ty;
                self.reject_nested_final(param_ty, rest, &refinement);
                if !self.param_rtys.contains_key(idx) {
                    let rty = self.inner.build(param_ty).vacuous();
                    self.param_rtys.insert(*idx, rty);
                }
                self.param_rtys
                    .get_mut(idx)
                    .unwrap()
                    .install_refinement_at(rest, refinement);
            }
            rty::TypePositionStep::Return => {
                self.reject_nested_final(self.ret_ty, rest, &refinement);
                if self.ret_rty.is_none() {
                    self.ret_rty = Some(self.inner.build(self.ret_ty).vacuous());
                }
                self.ret_rty
                    .as_mut()
                    .unwrap()
                    .install_refinement_at(rest, refinement);
            }
            rty::TypePositionStep::TypeArg(_) => {
                panic!("type position applied to a function type must start with a param or result step, not a type argument");
            }
        }
        self
    }
}

impl<'tcx, 'a, R> FunctionTemplateTypeBuilder<'tcx, 'a, R>
where
    R: TemplateRegistry,
{
    pub fn build(&mut self) -> rty::FunctionType {
        let mut builder = rty::TemplateBuilder::default();
        let mut param_rtys = IndexVec::<rty::FunctionParamIdx, _>::new();
        // A refinement written on any parameter makes the precondition written, as `requires`
        // does: the parameters it leaves out are unconstrained.
        let infers_precondition = self.param_refinement.is_none() && self.param_rtys.is_empty();
        for (idx, param_ty) in self.param_tys.iter().enumerate() {
            let param_rty = self
                .param_rtys
                .get(&idx.into())
                .cloned()
                .unwrap_or_else(|| {
                    let is_last = idx == self.param_tys.len() - 1;
                    if let Some(param_refinement) =
                        self.param_refinement.as_ref().filter(|_| is_last)
                    {
                        let mut rty = self.inner.build(param_ty.ty).vacuous();
                        rty.refinement.push_conj(param_refinement.clone());
                        rty
                    } else if is_last && infers_precondition {
                        self.inner
                            .for_template(self.registry)
                            .with_scope(&builder)
                            .build_refined(param_ty.ty)
                    } else if self.param_refinement.is_some() {
                        self.inner.build(param_ty.ty).vacuous()
                    } else {
                        self.inner
                            .for_template(self.registry)
                            .build(param_ty.ty)
                            .vacuous()
                    }
                });
            let param_rty = if param_ty.mutbl.is_mut() {
                // elaboration: treat mutabully declared variables as own
                param_rty.boxed()
            } else {
                param_rty
            };
            let param_sort = param_rty.ty.to_sort();
            let param_idx = param_rtys.push(param_rty);
            builder.add_dependency(param_idx, param_sort);
        }

        // elaboration: we need at least one predicate variable in parameter
        if self.param_tys.is_empty() {
            let param_rty = if let Some(param_refinement) = &self.param_refinement {
                rty::RefinedType::new(rty::Type::unit(), param_refinement.clone())
            } else {
                let unit_ty = self.inner.tcx.types.unit;
                self.inner
                    .for_template(self.registry)
                    .with_scope(&builder)
                    .build_refined(unit_ty)
            };
            param_rtys.push(param_rty);
        }

        let ret_rty = self.ret_rty.clone().unwrap_or_else(|| {
            self.inner
                .for_template(self.registry)
                .with_scope(&builder)
                .build_refined(self.ret_ty)
        });
        rty::FunctionType::new(param_rtys, ret_rty).with_abi(self.abi)
    }
}

fn discr_value<'tcx>(tcx: mir_ty::TyCtxt<'tcx>, discr: mir_ty::util::Discr<'tcx>) -> BigInt {
    let (size, signed) = discr.ty.int_size_and_signed(tcx);
    if signed {
        size.sign_extend(discr.val).into()
    } else {
        discr.val.into()
    }
}
