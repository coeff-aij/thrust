//! Translation of subtyping relations into CHC constraints.

use rustc_index::IndexVec;

use crate::chc;
use crate::chc::debug;
use crate::pretty::PrettyDisplayExt;

use super::{
    ClauseBuilderExt as _, Closed, EnumDefProvider, FunctionParamIdx, FunctionType, PointerKind,
    RefKind, RefinedType, RefinedTypeVar, Refinement, Type,
};

#[cfg(test)]
mod tests;

/// A scope for building clauses.
///
/// The construction of CHC clauses requires knowledge of the current
/// environment to determine variable sorts and include necessary premises.
/// This trait abstracts the preparation of a [`chc::ClauseBuilder`] to allow an
/// environment defined outside of this module (in Thrust, [`crate::refine::Env`])
/// to build a [`chc::ClauseBuilder`] equipped with in-scope variables and assumptions.
///
/// A scope also gives the definitions of enums, from which the facts of their payloads are read
/// ([`RefinedType::formula_with`]); without them a value's facts leave its enum payloads out.
pub trait ClauseScope {
    fn build_clause(&self) -> chc::ClauseBuilder;

    fn enum_defs(&self) -> Option<&dyn EnumDefProvider>;
}

impl<T> ClauseScope for &T
where
    T: ClauseScope,
{
    fn build_clause(&self) -> chc::ClauseBuilder {
        T::build_clause(self)
    }

    fn enum_defs(&self) -> Option<&dyn EnumDefProvider> {
        T::enum_defs(self)
    }
}

impl ClauseScope for chc::ClauseBuilder {
    fn build_clause(&self) -> chc::ClauseBuilder {
        self.clone()
    }

    fn enum_defs(&self) -> Option<&dyn EnumDefProvider> {
        None
    }
}

/// A clause builder as a scope, with the definitions of enums.
pub struct ScopedBuilder<'a> {
    pub builder: chc::ClauseBuilder,
    pub enum_defs: Option<&'a dyn EnumDefProvider>,
}

impl ClauseScope for ScopedBuilder<'_> {
    fn build_clause(&self) -> chc::ClauseBuilder {
        self.builder.clone()
    }

    fn enum_defs(&self) -> Option<&dyn EnumDefProvider> {
        self.enum_defs
    }
}

/// Produces CHC constraints for subtyping relations.
pub trait Subtyping {
    #[must_use]
    fn relate_sub_refined_type<T: chc::Var, U: chc::Var>(
        &self,
        got: &RefinedType<T>,
        expected: &RefinedType<U>,
    ) -> Vec<chc::Clause>;
}

impl<C> Subtyping for C
where
    C: ClauseScope,
{
    fn relate_sub_refined_type<T, U>(
        &self,
        got: &RefinedType<T>,
        expected: &RefinedType<U>,
    ) -> Vec<chc::Clause>
    where
        T: chc::Var,
        U: chc::Var,
    {
        relate_refined_type(self, got, expected, Relation::Sub, Position::Top)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Relation {
    Sub,
    Equal,
}

/// Whether the value variable of a relation is the value related, or a position in a type related
/// by an enclosing relation (an element, a pointee, a parameter or the result of a function type),
/// whose value variable is bound afresh and stands for any value of that position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Position {
    Top,
    Nested,
}

#[must_use]
fn relate_type<C, T, U>(
    scope: &C,
    got: &Type<T>,
    expected: &Type<U>,
    relation: Relation,
) -> Vec<chc::Clause>
where
    C: ClauseScope,
    T: chc::Var,
    U: chc::Var,
{
    tracing::debug!(got = %got.display(), expected = %expected.display(), ?relation, "relate_type");

    let mut clauses = Vec::new();
    match (got, expected) {
        (Type::Int(_) | Type::UInt(_), Type::Int(_) | Type::UInt(_))
        | (Type::Char, Type::Char)
        | (Type::Bool, Type::Bool)
        | (Type::String, Type::String)
        | (Type::Opaque, Type::Opaque)
        | (Type::Never, Type::Never) => {}
        (Type::BitVec(got), Type::BitVec(expected)) if got == expected => {}
        (Type::Enum(got), Type::Enum(expected)) if got.symbol() == expected.symbol() => {
            for (got_ty, expected_ty) in got.args.iter().zip(expected.args.iter()) {
                let cs =
                    relate_refined_type(scope, got_ty, expected_ty, relation, Position::Nested);
                clauses.extend(cs);
            }
        }
        (Type::Tuple(got), Type::Tuple(expected)) if got.elems.len() == expected.elems.len() => {
            for (got_ty, expected_ty) in got.elems.iter().zip(expected.elems.iter()) {
                let cs =
                    relate_refined_type(scope, got_ty, expected_ty, relation, Position::Nested);
                clauses.extend(cs);
            }
        }
        (Type::Pointer(got), Type::Pointer(expected)) if got.kind == expected.kind => {
            let elem_relation = match got.kind {
                PointerKind::Ref(RefKind::Immut) => relation,
                PointerKind::Own | PointerKind::Ref(RefKind::Mut) => Relation::Equal,
            };
            let cs = relate_refined_type(
                scope,
                &got.elem,
                &expected.elem,
                elem_relation,
                Position::Nested,
            );
            clauses.extend(cs);
        }
        (Type::Function(got), Type::Function(expected))
            if got.params.len() == expected.params.len() =>
        {
            let mut builder = ScopedBuilder {
                builder: chc::ClauseBuilder::default(),
                enum_defs: scope.enum_defs(),
            };
            for (param_idx, param_rty) in got.params.iter_enumerated() {
                let param_sort = param_rty.ty.to_sort();
                if !param_sort.is_singleton() {
                    let chc_var = builder
                        .builder
                        .add_mapped_var(param_idx, param_sort.clone());
                    builder.builder.add_environment_origin(
                        debug::origin::Entry::parameter(param_idx, &param_sort)
                            .var_mapping(param_idx, chc_var),
                    );
                }
            }
            for (got_ty, expected_ty) in got.params.iter().zip(expected.params.iter()) {
                let cs =
                    relate_refined_type(&builder, expected_ty, got_ty, relation, Position::Nested);
                clauses.extend(cs);
            }
            let cs = relate_refined_type(
                &builder,
                &got.ret,
                &expected.ret,
                relation,
                Position::Nested,
            );
            clauses.extend(cs);
        }
        (Type::Seq { elem: got, .. }, Type::Seq { elem: expected, .. }) => {
            clauses.extend(relate_refined_type(
                scope,
                got,
                expected,
                relation,
                Position::Nested,
            ));
        }
        (Type::Array(got), Type::Array(expected)) => {
            let cs1 = relate_refined_type(
                scope,
                &got.index,
                &expected.index,
                relation,
                Position::Nested,
            );
            clauses.extend(cs1);
            let cs2 =
                relate_refined_type(scope, &got.elem, &expected.elem, relation, Position::Nested);
            clauses.extend(cs2);
        }
        (Type::Param(got), Type::Param(expected))
            if got.forall_sort_idx == expected.forall_sort_idx => {}
        // An opaque function pointer, as a closure seen from outside its body holds one, relates
        // to no function type (`OpaqueFnPtrs` in `refine::template`). Relying on this is sound
        // because every closure value passed the construction check in `check_closure_captures`,
        // so a function pointer seen as opaque outside the body was already related to the type
        // the body takes it at. The other sources of opaque types that meet a function type here
        // (trait objects, raw pointers, `DynModel`) have no function pointer's Rust type.
        (Type::Function(_), Type::Opaque) | (Type::Opaque, Type::Function(_)) => {}
        (Type::Alias(got), Type::Alias(expected))
            if got.forall_sort_index() == expected.forall_sort_index() => {}
        _ => rustc_middle::ty::tls::with(|tcx| {
            tcx.dcx().fatal(format!(
                "thrust: inconsistent types: got={}, expected={} (for example a struct built \
                 through a `Model` of another shape than its fields, which is not supported)",
                got.display(),
                expected.display()
            ))
        }),
    }
    clauses
}

#[must_use]
fn relate_refined_type<C, T, U>(
    scope: &C,
    got: &RefinedType<T>,
    expected: &RefinedType<U>,
    relation: Relation,
    position: Position,
) -> Vec<chc::Clause>
where
    C: ClauseScope,
    T: chc::Var,
    U: chc::Var,
{
    tracing::debug!(got = %got.display(), expected = %expected.display(), ?relation, "relate_refined_type");

    let got = got.clone().normalize_tuple_refinements();
    let expected = expected.clone().normalize_tuple_refinements();
    let mut clauses = relate_type(scope, &got.ty, &expected.ty, relation);

    // A clause whose head is `true` is dropped by `push_clause`, so it is not built: building
    // one instantiates the whole environment.
    let head = head_of(&got.ty, &expected, position, scope.enum_defs());
    if !head.is_top() {
        let cs = scope
            .build_clause()
            .with_value_var(&got.ty)
            .add_body(got.formula_with(scope.enum_defs()))
            .head(head);
        clauses.extend(cs);
    }

    if relation == Relation::Equal {
        let head = head_of(&expected.ty, &got, position, scope.enum_defs());
        if !head.is_top() {
            let cs = scope
                .build_clause()
                .with_value_var(&expected.ty)
                .add_body(expected.formula_with(scope.enum_defs()))
                .head(head);
            clauses.extend(cs);
        }
    }

    clauses
}

/// The head of a clause relating a value of `got_ty` to `expected`: the refinement of `expected`,
/// and, at the top, the range of [`Type::UInt`] at each position where a value enters it.
///
/// A value of [`Type::UInt`] is assumed in its range wherever it is in the environment, so an
/// integer that becomes one, such as the result of a cast or of a checked operation, has to be
/// shown in range where it does. A nested position is checked through the value at the top,
/// whose refinement is what says something about it.
fn head_of<T, U>(
    got_ty: &Type<T>,
    expected: &RefinedType<U>,
    position: Position,
    enum_defs: Option<&dyn EnumDefProvider>,
) -> Refinement<U>
where
    T: chc::Var,
    U: chc::Var,
{
    let mut head = expected.refinement.clone();
    if position == Position::Top {
        head.push_conj(int_range_facts(got_ty, &expected.ty, enum_defs));
    }
    head
}

/// The range of the integer type of `expected` at each position where a value of `got` enters
/// it: `v >= 0` where an integer of [`Type::Int`] becomes a [`Type::UInt`], and the bounds of
/// [`super::int_range`] where `got` is not a type within that range, through tuples and the
/// current value of pointers; and all the facts ([`super::type_fact_checks`]) of the elements of a
/// sequence type entered from one of another element type, and of an enum type entered at other
/// arguments whose values have facts.
/// The final value of a mutable reference is produced by its borrower, which is checked where it
/// writes it.
fn int_range_facts<T, U>(
    got: &Type<T>,
    expected: &Type<U>,
    enum_defs: Option<&dyn EnumDefProvider>,
) -> Refinement<U>
where
    T: chc::Var,
    U: chc::Var,
{
    let value = || chc::Term::var(RefinedTypeVar::Value);
    let mut facts = Refinement::top();
    match (got, expected) {
        (Type::Int(_) | Type::UInt(_), Type::Int(_) | Type::UInt(_)) => {
            for atom in bounds_to_check(got, expected, value()) {
                facts.push_conj(atom.into());
            }
        }
        // The elements of a sequence have the facts of their type (`RefinedType::formula_with`),
        // checked of a sequence of another element type entering it, as an enum's below.
        (Type::Seq { elem: got, .. }, Type::Seq { elem: expected, .. })
            if !fits(&got.ty, &expected.ty)
                && got.ty.clone().strip_refinement() != expected.ty.clone().strip_refinement() =>
        {
            let Some(defs) = enum_defs else {
                unimplemented!(
                    "a sequence of {} entering one of {} without the enums' definitions",
                    got.ty.display(),
                    expected.ty.display()
                );
            };
            let expected = Type::Seq {
                elem: Box::new(RefinedType::unrefined(
                    expected.ty.clone().strip_refinement(),
                )),
                fixed_len: None,
            };
            if !super::has_range_facts(&expected, defs, &mut Vec::new()) {
                return facts;
            }
            facts.push_conj(
                super::type_fact_checks(&expected, defs)
                    .unwrap_or_else(|ty| {
                        let message = format!(
                            "a sequence entering {}: the ranges of the integers a recursive enum \
                             holds cannot be checked",
                            ty.display()
                        );
                        rustc_middle::ty::tls::with(|tcx| tcx.dcx().fatal(message))
                    })
                    .map_free_var(|v| match v {}),
            );
        }
        (Type::Tuple(got), Type::Tuple(expected)) if got.elems.len() == expected.elems.len() => {
            for (index, (got, expected)) in got.elems.iter().zip(&expected.elems).enumerate() {
                facts.push_conj(
                    int_range_facts(&got.ty, &expected.ty, enum_defs)
                        .subst_value_var(|| value().tuple_proj(index)),
                );
            }
        }
        (Type::Pointer(got), Type::Pointer(expected)) if got.kind == expected.kind => {
            facts.push_conj(
                int_range_facts(&got.elem.ty, &expected.elem.ty, enum_defs)
                    .subst_value_var(|| expected.kind.deref_term(value())),
            );
        }
        // An enum's payloads have facts (`RefinedType::formula_with`): those of its `char`s, and
        // under `THRUST_CHECK_OVERFLOW` those of its integers. A value entering the type at other
        // arguments (a type parameter, an alias, another integer type) is checked against them
        // when the type has any; without the enums' definitions that cannot be told, which no
        // analysis scope lacks.
        (Type::Enum(_), Type::Enum(_))
            if got.clone().strip_refinement() != expected.clone().strip_refinement() =>
        {
            let expected = expected.clone().strip_refinement();
            let Some(defs) = enum_defs else {
                unimplemented!(
                    "a value of {} entering {} without the enums' definitions",
                    got.display(),
                    expected.display()
                );
            };
            if super::has_payload_facts(&expected, defs) {
                facts.push_conj(
                    super::type_fact_checks(&expected, defs)
                        .unwrap_or_else(|ty| {
                            // This layer has no span; the analysis knows the value only by type.
                            let message = format!(
                                "a value of {} entering {}: the ranges of the integers a \
                                 recursive enum holds cannot be checked",
                                got.display(),
                                ty.display()
                            );
                            rustc_middle::ty::tls::with(|tcx| tcx.dcx().fatal(message))
                        })
                        .map_free_var(|v| match v {}),
                );
            }
        }
        _ => {}
    }
    facts
}

/// The lengths of arrays that `expected` states of a value and `got` does not, at the positions that
/// [`int_range_facts`] looks at outside sequences and enums. The type of a value read there states no
/// length, but the lengths in a ghost term (`Analyzer::check_array_lengths`) are proved from those of
/// its variables, which are assumed inside sequences and enums too (#790). The relation of two types
/// does not ask for lengths, since the type of an array that was the element of a slice has lost its
/// length, which the array still has.
pub fn lengths_to_prove<T, U>(got: &Type<T>, expected: &Type<U>) -> Refinement<U>
where
    U: chc::Var,
{
    let value = || chc::Term::var(RefinedTypeVar::Value);
    let mut lengths = Refinement::top();
    match (got, expected) {
        (
            Type::Seq { fixed_len: got, .. },
            Type::Seq {
                fixed_len: Some(len),
                ..
            },
        ) if *got != Some(*len) => {
            lengths.push_conj(super::seq_len_atom(*len, value()).into());
        }
        (Type::Tuple(got), Type::Tuple(expected)) => {
            for (index, (got, expected)) in got.elems.iter().zip(&expected.elems).enumerate() {
                lengths.push_conj(
                    lengths_to_prove(&got.ty, &expected.ty)
                        .subst_value_var(|| value().tuple_proj(index)),
                );
            }
        }
        (Type::Pointer(got), Type::Pointer(expected)) => {
            lengths.push_conj(
                lengths_to_prove(&got.elem.ty, &expected.elem.ty)
                    .subst_value_var(|| expected.kind.deref_term(value())),
            );
        }
        (
            Type::Int(_)
            | Type::UInt(_)
            | Type::Char
            | Type::BitVec(_)
            | Type::Bool
            | Type::String
            | Type::Opaque
            | Type::Never
            | Type::Param(_)
            | Type::Alias(_)
            | Type::Function(_)
            | Type::Pointer(_)
            | Type::Tuple(_)
            | Type::Array(_)
            | Type::Seq { .. }
            | Type::Enum(_),
            _,
        ) => {}
    }
    lengths
}

/// Whether `expected`, a type of the sort of `got`, states more of what is behind a `&mut` than `got`
/// does. The facts of a `&mut` type hold of the final value too, and that one is written later, at the
/// type of the borrow, so it cannot be proved of a value that comes to be an `expected`.
pub fn states_more_behind_mut(got: &Type<Closed>, expected: &Type<Closed>) -> bool {
    if let (Type::Pointer(got), Type::Pointer(expected)) = (got, expected) {
        if expected.is_mut() {
            return !has_facts_of(&got.elem.ty, &expected.elem.ty, None);
        }
    }
    let mut parts = got.children().into_iter().zip(expected.children());
    parts.any(|(got, expected)| states_more_behind_mut(&got.ty, &expected.ty))
}

#[must_use]
pub fn relate_sub_param_types(
    got: &IndexVec<FunctionParamIdx, RefinedType<FunctionParamIdx>>,
    expected: &IndexVec<FunctionParamIdx, RefinedType<FunctionParamIdx>>,
    enum_defs: Option<&dyn EnumDefProvider>,
) -> Vec<chc::Clause> {
    assert_eq!(got.len(), expected.len());

    let mut clauses = Vec::new();
    let mut builder = chc::ClauseBuilder::default();

    for (param_idx, param_rty) in got.iter_enumerated() {
        let param_sort = param_rty.ty.to_sort();
        if !param_sort.is_singleton() {
            let chc_var = builder.add_mapped_var(param_idx, param_sort.clone());
            builder.add_environment_origin(
                debug::origin::Entry::parameter(param_idx, &param_sort)
                    .var_mapping(param_idx, chc_var),
            );
        }
    }

    // A parameter's refinement is assumed of the parameters after it, as at a call site.
    for ((param_idx, got_ty), expected_ty) in got.iter_enumerated().zip(expected.iter()) {
        let scope = ScopedBuilder {
            builder: builder.clone(),
            enum_defs,
        };
        clauses.extend(scope.relate_sub_refined_type(expected_ty, got_ty));
        if expected_ty.refinement.is_top() {
            continue;
        }
        if expected_ty.ty.to_sort().is_singleton() {
            builder
                .with_value_var(&expected_ty.ty)
                .add_body(expected_ty.formula_with(enum_defs));
        } else {
            builder
                .with_mapped_value_var(param_idx)
                .add_body(expected_ty.formula_with(enum_defs));
        }
    }

    clauses
}

/// The clauses for `got`, the contract of a method of a trait impl, to refine `expected`, the
/// trait's contract of that method at the impl: under `expected`'s precondition, `got`'s holds and
/// `got`'s postcondition implies `expected`'s.
///
/// This is Creusot's refinement obligation (`translation/traits.rs`, `logic_refinement_term`).
/// Unlike the subtyping of two function types, the parameters are related at the same values and
/// the postconditions under `expected`'s precondition.
#[must_use]
pub fn relate_refining_function_type(
    got: &FunctionType,
    expected: &FunctionType,
    enum_defs: Option<&dyn EnumDefProvider>,
) -> Vec<chc::Clause> {
    assert_eq!(got.params.len(), expected.params.len());

    let mut builder = chc::ClauseBuilder::default();
    for (param_idx, param_rty) in expected.params.iter_enumerated() {
        let param_sort = param_rty.ty.to_sort();
        if !param_sort.is_singleton() {
            let chc_var = builder.add_mapped_var(param_idx, param_sort.clone());
            builder.add_environment_origin(
                debug::origin::Entry::parameter(param_idx, &param_sort)
                    .var_mapping(param_idx, chc_var),
            );
        }
    }
    for (param_idx, param_rty) in expected.params.iter_enumerated() {
        builder
            .with_mapped_value_var(param_idx)
            .add_body(param_rty.formula_with(enum_defs));
    }

    let mut clauses = Vec::new();
    // The two spans tell the report which way a clause goes.
    let requires = tracing::info_span!("refining_requires").entered();
    for ((param_idx, got_rty), expected_rty) in got.params.iter_enumerated().zip(&expected.params) {
        let scope = ScopedBuilder {
            builder: builder.clone(),
            enum_defs,
        };
        clauses.extend(relate_type(
            &scope,
            &expected_rty.ty,
            &got_rty.ty,
            Relation::Sub,
        ));
        if !got_rty.refinement.is_top() {
            clauses.extend(
                builder
                    .clone()
                    .with_mapped_value_var(param_idx)
                    .head(got_rty.refinement.clone()),
            );
        }
    }
    drop(requires);
    let _ensures = tracing::info_span!("refining_ensures").entered();
    let scope = ScopedBuilder {
        builder: builder.clone(),
        enum_defs,
    };
    clauses.extend(relate_type(
        &scope,
        &got.ret.ty,
        &expected.ret.ty,
        Relation::Sub,
    ));
    if !expected.ret.refinement.is_top() {
        clauses.extend(
            builder
                .clone()
                .with_value_var(&got.ret.ty)
                .add_body(got.ret.formula_with(enum_defs))
                .head(expected.ret.refinement.clone()),
        );
    }
    clauses
}

/// The bounds of the integer type `expected` that the value `x` of `got`, an integer type or
/// `char`, may be outside of.
fn bounds_to_check<T, U, V>(
    got: &Type<T>,
    expected: &Type<U>,
    x: chc::Term<V>,
) -> impl Iterator<Item = chc::Atom<V>>
where
    V: Clone,
{
    let bounds = super::int_range_bounds(expected, x).expect("an integer type");
    // An unsigned value entering an unsigned type is already `>= 0`, as is a code point.
    let nonnegative = matches!((got, expected), (Type::UInt(_) | Type::Char, Type::UInt(_)));
    let in_range = fits(got, expected);
    let lower = bounds.lower.filter(|_| !nonnegative);
    lower
        .into_iter()
        .chain(bounds.upper)
        .filter(move |_| !in_range)
}

/// Whether a value of `got` may be taken as one of `expected`, whatever is read of it there: where
/// the two types have the same form, `got` has every fact that `expected` states, and where their
/// forms differ, `expected` states none ([`holds_facts`]). The facts are the ranges of integers,
/// the code points of `char`s and the lengths of arrays.
///
/// What depends on a type parameter is no reason for a no here: it is asked at each instance used
/// (`Analyzer::has_other_model_at_instance`).
///
/// An enum is looked into by its definition in `enum_defs`. Two types of one sort need none: the enums
/// in them are the same and are compared by their arguments.
pub fn has_facts_of(
    got: &Type<Closed>,
    expected: &Type<Closed>,
    enum_defs: Option<&dyn EnumDefProvider>,
) -> bool {
    if !holds_facts(expected, enum_defs, &mut Vec::new()) {
        return true;
    }
    let holds =
        |got: &Type<Closed>, expected: &Type<Closed>| has_facts_of(got, expected, enum_defs);
    match (got, expected) {
        (Type::Param(_) | Type::Alias(_) | Type::Never, _) | (Type::Char, Type::Char) => true,
        (Type::Int(_) | Type::UInt(_) | Type::Char, Type::Int(_) | Type::UInt(_)) => {
            let x = chc::Term::var(RefinedTypeVar::<Closed>::Value);
            bounds_to_check(got, expected, x).next().is_none()
        }
        (Type::Tuple(got), Type::Tuple(expected)) if got.elems.len() == expected.elems.len() => {
            let mut elems = got.elems.iter().zip(&expected.elems);
            elems.all(|(got, expected)| holds(&got.ty, &expected.ty))
        }
        (Type::Pointer(got), Type::Pointer(expected)) if got.kind == expected.kind => {
            holds(&got.elem.ty, &expected.elem.ty)
        }
        (
            Type::Seq {
                elem: got,
                fixed_len: got_len,
            },
            Type::Seq {
                elem: expected,
                fixed_len: len,
            },
        ) => (len.is_none() || got_len == len) && holds(&got.ty, &expected.ty),
        (Type::Array(got), Type::Array(expected)) => {
            holds(&got.index.ty, &expected.index.ty) && holds(&got.elem.ty, &expected.elem.ty)
        }
        (Type::Enum(got), Type::Enum(expected)) if got.symbol() == expected.symbol() => {
            let mut args = got.args.iter().zip(&expected.args);
            args.all(|(got, expected)| holds(&got.ty, &expected.ty))
        }
        (Type::Function(got), Type::Function(expected))
            if got.params.len() == expected.params.len() =>
        {
            let closed = |ty: &RefinedType<FunctionParamIdx>| ty.clone().strip_refinement();
            let mut params = got.params.iter().zip(&expected.params);
            params.all(|(got, expected)| holds(&closed(expected), &closed(got)))
                && holds(&closed(&got.ret), &closed(&expected.ret))
        }
        _ => false,
    }
}

/// Whether a part of a value of `ty` has a fact where it is read: an integer with a range, a
/// `char`, an array of a known length, or a function, which has a contract. Unlike
/// [`super::has_range_facts`], which tells what is assumed of the value as a whole, this counts
/// those in the payloads of an enum and in the elements of a sequence in every mode. An enum met
/// again on the way (`visited`) adds only what its arguments do.
fn holds_facts(
    ty: &Type<Closed>,
    enum_defs: Option<&dyn EnumDefProvider>,
    visited: &mut Vec<chc::DatatypeSymbol>,
) -> bool {
    match ty {
        Type::Int(_) | Type::UInt(_) => {
            let x = chc::Term::var(RefinedTypeVar::<Closed>::Value);
            super::int_range_atoms(ty, x).is_some_and(|atoms| !atoms.is_empty())
        }
        Type::Char | Type::Function(_) => true,
        Type::Tuple(ty) => {
            let mut elems = ty.elems.iter();
            elems.any(|elem| holds_facts(&elem.ty, enum_defs, visited))
        }
        Type::Pointer(ty) => holds_facts(&ty.elem.ty, enum_defs, visited),
        Type::Seq { elem, fixed_len } => {
            fixed_len.is_some() || holds_facts(&elem.ty, enum_defs, visited)
        }
        Type::Array(ty) => {
            holds_facts(&ty.index.ty, enum_defs, visited)
                || holds_facts(&ty.elem.ty, enum_defs, visited)
        }
        Type::Enum(ty) if visited.contains(ty.symbol()) => {
            let mut args = ty.args.iter();
            args.any(|arg| holds_facts(&arg.ty, enum_defs, visited))
        }
        Type::Enum(ty) => {
            let known = enum_defs.filter(|enum_defs| enum_defs.has_enum_def(ty.symbol()));
            let Some(variants) = known.map(|enum_defs| ty.variants(enum_defs)) else {
                return true;
            };
            visited.push(ty.symbol().clone());
            let mut fields = variants.iter().flat_map(|variant| &variant.field_tys);
            let found = fields.any(|field| holds_facts(field, enum_defs, visited));
            visited.pop();
            found
        }
        Type::Bool
        | Type::BitVec(_)
        | Type::String
        | Type::Opaque
        | Type::Never
        | Type::Param(_)
        | Type::Alias(_) => false,
    }
}

/// Whether every value of the integer type `got` is in the range of the integer type `expected`.
fn fits<T, U>(got: &Type<T>, expected: &Type<U>) -> bool {
    match (got, expected) {
        (Type::UInt(Some(got)), Type::UInt(Some(expected))) => got <= expected,
        (Type::UInt(Some(got)), Type::Int(Some(expected))) => got < expected,
        (Type::Int(Some(got)), Type::Int(Some(expected))) => got <= expected,
        _ => false,
    }
}
