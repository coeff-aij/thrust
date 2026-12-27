//! The sets that variables over type parameters range over where the parameters stand for types.
//!
//! A formula over a type parameter `T` binds a variable at `T::Ty`, and is proved for every type
//! `T`. Where `T` stands for a type `X`, the sort of the variable may hold more than the values that
//! have the facts of `X`: every integer for `usize`, a sequence of any length for `[i64; 2]`.
//! Neither set is the one the proof speaks of. The proof may rest on a law of `T`, which `X` shows
//! only of values with its facts; and it may speak of a term that is none of them, as the value of a
//! logic function or `s[i]` past the end of `s`. So the variable ranges over a set, a [`TypeRange`],
//! of which a query knows only that it holds every value with the facts of `X`, and the query has
//! to hold for every such set. For the set of all values of the sort it is the query that restricts
//! no variable. Verus guards a variable over a type parameter by `has_type(x, T)`, an uninterpreted
//! predicate, likewise.
//!
//! That a value is in the set is known by the law, or because the value is one that a run computed
//! ([`ValuesOfRun`]): a binding is assumed to have fewer facts than its value has. Both only help a
//! query to hold: it is no less refused without them.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash as _, Hasher as _};
use std::rc::Rc;

use super::{
    elem_of_array, elem_of_seq, enum_payload_var, fact_checks, for_each_elem, for_each_index,
    premise_formula, stops_at_enum, ArrayLen, Closed, EnumDefProvider, EnumPayloads, EnumType,
    EnumsAtInstance, FactsCx, FactsUse, RefinedType, RefinedTypeVar, Refinement, StatedFacts, Type,
};
use crate::chc;

/// The types of the fields of an enum's variants.
type FieldTypes = Vec<Vec<Type<Closed>>>;

/// The set that a variable over a type parameter ranges over where the parameter stands for the type
/// with the facts of `ty` (see the module's documentation).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypeRange {
    ty: Type<Closed>,
    /// The payloads of the enums in `ty`, which say with it which facts its values have; none where
    /// they are not known.
    payloads: Vec<(EnumType<Closed>, Option<FieldTypes>)>,
    /// The name of the type where the facts of its values are not known.
    unknown_facts: Option<String>,
}

/// A formula that says of a value which ranges parts of it are in, with those ranges.
type RangeFormula<V> = (chc::Formula<V>, Vec<TypeRange>);

impl TypeRange {
    /// `None` where every value of the sort of `ty` is one of `ty` for a formula: a variable at `ty`
    /// is given the code points of the `char`s in it ([`super::binder_facts_formula`]).
    fn of(ty: &Type<Closed>, defs: &dyn EnumDefProvider) -> Option<Self> {
        let facts = |stated| {
            let mut cx = FactsCx::new(FactsUse::Assumed, Some(defs));
            cx.stated = stated;
            let facts: Refinement<Closed> = RefinedType::unrefined(ty.clone()).facts(&mut cx);
            cx.unsupported.is_none().then_some(facts)
        };
        let all = facts(StatedFacts::All);
        (all.is_none() || all != facts(StatedFacts::CharCodePoints))
            .then(|| Self::with_payloads(ty, defs))
    }

    pub(super) fn with_payloads(ty: &Type<Closed>, defs: &dyn EnumDefProvider) -> Self {
        fn collect(
            ty: &Type<Closed>,
            defs: &dyn EnumDefProvider,
            payloads: &mut Vec<(EnumType<Closed>, Option<FieldTypes>)>,
        ) {
            for child in ty.children() {
                collect(&child.ty, defs, payloads);
            }
            let Type::Enum(ty) = ty else { return };
            let enclosing: Vec<_> = payloads.iter().map(|(ty, _)| ty.clone()).collect();
            if stops_at_enum(&enclosing, ty) {
                return;
            }
            let known = defs.has_enum_def(&ty.symbol) && defs.knows_payloads(ty);
            let field_tys = known.then(|| {
                let variants = ty.variants(defs).into_iter();
                variants.map(|variant| variant.field_tys).collect()
            });
            payloads.push((ty.clone(), field_tys.clone()));
            for ty in field_tys.iter().flatten().flatten() {
                collect(ty, defs, payloads);
            }
        }
        let mut payloads = Vec::new();
        collect(ty, defs, &mut payloads);
        TypeRange {
            ty: ty.clone().without_unused_widths(),
            payloads,
            unknown_facts: None,
        }
    }

    pub fn pred(&self) -> chc::ForallPred {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.hash(&mut hasher);
        chc::ForallPred::new(
            format!("in_type_{:016x}", hasher.finish()),
            String::new(),
            Vec::new(),
            vec![self.ty.to_sort()],
        )
    }

    pub(super) fn atom<V>(&self, value: chc::Term<V>) -> chc::Formula<V> {
        chc::Formula::Atom(chc::Atom::new(self.pred().into(), vec![value]))
    }

    /// Whether the length of an array in a value is a const parameter.
    fn has_unknown_length(&self) -> bool {
        let field_tys = self.payloads.iter().filter_map(|(_, tys)| tys.as_ref());
        let mut tys = std::iter::once(&self.ty).chain(field_tys.flatten().flatten());
        tys.any(has_unknown_length)
    }

    /// `forall x. facts(x) => in(x)`; `None` where the facts are not known, or no finite formula
    /// states them: those of an enum that recurs in its own payload, and the length of an array that
    /// is a const parameter.
    pub fn law(
        &self,
        mut fresh: impl FnMut() -> chc::UserQuantifiedVarId,
        defs: &dyn EnumDefProvider,
    ) -> Option<chc::Formula> {
        if self.unknown_facts.is_some() || self.has_unknown_length() {
            return None;
        }
        let sort = self.ty.to_sort();
        let var = fresh();
        let value = chc::Term::UserQuantifiedVar(sort.clone(), var);
        let (facts, ranges) = premise_formula(&self.ty, value.clone(), fresh, defs);
        if !ranges.is_empty() {
            return None;
        }
        let mut vars = vec![(var, sort)];
        let mut law = self.atom(value);
        if let Some((payloads, facts)) = facts {
            vars.extend(payloads);
            law = facts.implies(law);
        }
        law.simplify();
        Some(chc::Formula::forall(vars, law))
    }
}

fn has_unknown_length(ty: &Type<Closed>) -> bool {
    let unknown = |len: &Option<ArrayLen>| matches!(len, Some(ArrayLen::Unknown(_)));
    matches!(ty, Type::Seq { fixed_len, .. } if unknown(fixed_len))
        || ty
            .children()
            .into_iter()
            .any(|child| has_unknown_length(&child.ty))
}

/// The ranges of a variable that is bound at a type over type parameters and has the type `ty`
/// here, as a formula about `value`: each part that stands for a type parameter is in the range of
/// its type. `generic` is the type before the parameters are instantiated, with `!` for them
/// (`TypeBuilder::erasing_params`).
pub fn ranges_of_instances<V: Clone>(
    ty: &Type<Closed>,
    generic: &Type<Closed>,
    value: chc::Term<V>,
    defs: &dyn EnumDefProvider,
) -> RangeFormula<V> {
    in_ranges_of_instances(ty, generic, value, defs, |_, range, value| {
        range.atom(value)
    })
}

/// What is asked of `value`, an argument of a parameter of a type over type parameters that is `ty`
/// here: that it is in the ranges of [`ranges_of_instances`], as what is shown of the function over
/// its type parameters is of values in them. The length of an array that is a const parameter has one
/// value where the argument is passed, which the law of a range does not know: an argument that has
/// the facts with that length is in the range too.
pub fn argument_in_ranges<V: Clone>(
    ty: &Type<Closed>,
    generic: &Type<Closed>,
    value: chc::Term<V>,
    defs: &dyn EnumDefProvider,
) -> RangeFormula<V> {
    in_ranges_of_instances(ty, generic, value, defs, |parts, range, value| {
        let in_range = range.atom(value.clone());
        match parts.facts_with_unknown_length(range, value) {
            Some(facts) => facts.or(in_range),
            None => in_range,
        }
    })
}

/// [`ranges_of_instances`], where `state` says that a part is in its range.
fn in_ranges_of_instances<V: Clone>(
    ty: &Type<Closed>,
    generic: &Type<Closed>,
    value: chc::Term<V>,
    defs: &dyn EnumDefProvider,
    state: impl Fn(&Parts, &TypeRange, chc::Term<V>) -> chc::Formula<V>,
) -> RangeFormula<V> {
    let mut ranges = Vec::new();
    let mut parts = Parts::new(defs);
    let formula = parts.instances(ty, generic, value, &mut ranges, &state);
    let formula = formula.expect("an enum that recurs is met inside itself");
    (formula, ranges)
}

/// The ranges that a value of `ty` and its parts may be asked to be in where a binding of it goes
/// without some of the facts that put it there.
pub fn ranges_beyond_binding(ty: &Type<Closed>, defs: &dyn EnumDefProvider) -> Vec<TypeRange> {
    fn collect(parts: &mut Parts, ty: &Type<Closed>, ranges: &mut Vec<TypeRange>) {
        let facts = |stated| {
            let mut cx = FactsCx::new(FactsUse::Assumed, Some(parts.defs));
            cx.stated = stated;
            let facts: Refinement<Closed> = RefinedType::unrefined(ty.clone()).facts(&mut cx);
            (facts, cx.unsupported.is_some())
        };
        if facts(StatedFacts::All) == (facts(StatedFacts::OfBinding).0, false) {
            return;
        }
        ranges.extend(TypeRange::of(ty, parts.defs));
        if parts.follows(ty) == Ok(true) {
            let value = chc::Term::<Closed>::null();
            let _ = parts.of_each(ty, value, |parts, _, ty, _| {
                collect(parts, ty, ranges);
                Ok::<_, std::convert::Infallible>(chc::Formula::top())
            });
        }
    }
    let mut ranges = Vec::new();
    collect(&mut Parts::new(defs), ty, &mut ranges);
    ranges
}

/// The range of a variable that is bound at a type over type parameters and has the type `name`
/// here, with the model `model_ty`, where the facts of its values are not known.
pub fn range_of_unknown_facts<V>(
    model_ty: &Type<Closed>,
    name: String,
    value: chc::Term<V>,
) -> RangeFormula<V> {
    let range = TypeRange {
        ty: model_ty.clone(),
        payloads: Vec::new(),
        unknown_facts: Some(name),
    };
    (range.atom(value), vec![range])
}

/// Adds `part` to the conjunction `stated`.
fn conjoin<V>(stated: &mut chc::Formula<V>, part: chc::Formula<V>) {
    if stated.is_top() {
        *stated = part;
    } else if !part.is_top() {
        stated.push_conj(part);
    }
}

/// The place of a part directly in a value: a child of its type, or the field of a variant.
#[derive(Debug, Clone, Copy)]
enum Place {
    Child(usize),
    Field { variant: usize, field: usize },
}

impl Place {
    fn ty(self, whole: &Type<Closed>, defs: &dyn EnumDefProvider) -> Type<Closed> {
        match (self, whole) {
            (Place::Child(index), _) => whole.children()[index].ty.clone(),
            (Place::Field { variant, field }, Type::Enum(ty)) => {
                ty.variants(defs)[variant].field_tys[field].clone()
            }
            (Place::Field { .. }, _) => unreachable!("only an enum has variants"),
        }
    }
}

/// A walk over the parts of a value, outside the payloads that an enum has inside its own.
struct Parts<'a> {
    defs: &'a dyn EnumDefProvider,
    enclosing: Vec<EnumType<Closed>>,
    seq_depth: usize,
}

impl<'a> Parts<'a> {
    fn new(defs: &'a dyn EnumDefProvider) -> Self {
        Parts {
            defs,
            enclosing: Vec::new(),
            seq_depth: 0,
        }
    }

    /// What `state` says of each part directly in `value`, of type `ty`: of every element of a
    /// sequence or an array, and of the payload of the variant that the value is.
    fn of_each<V: Clone, E>(
        &mut self,
        ty: &Type<Closed>,
        value: chc::Term<V>,
        mut state: impl FnMut(
            &mut Self,
            Place,
            &Type<Closed>,
            chc::Term<V>,
        ) -> Result<chc::Formula<V>, E>,
    ) -> Result<chc::Formula<V>, E> {
        let mut stated = chc::Formula::top();
        match ty {
            Type::Tuple(ty) => {
                for (index, elem) in ty.elems.iter().enumerate() {
                    let part = value.clone().tuple_proj(index);
                    conjoin(
                        &mut stated,
                        state(self, Place::Child(index), &elem.ty, part)?,
                    );
                }
            }
            Type::Pointer(ty) => {
                let current = ty.kind.deref_term(value.clone());
                let final_ = ty.is_mut().then(|| value.mut_final());
                for part in std::iter::once(current).chain(final_) {
                    conjoin(
                        &mut stated,
                        state(self, Place::Child(0), &ty.elem.ty, part)?,
                    );
                }
            }
            Type::Seq { elem, .. } => {
                let depth = self.seq_depth;
                let part = elem_of_seq(&value, depth);
                self.seq_depth += 1;
                let of_elem = state(self, Place::Child(0), &elem.ty, part);
                self.seq_depth -= 1;
                stated = for_each_elem(value, depth, of_elem?);
            }
            Type::Array(ty) => {
                let (depth, index) = (self.seq_depth, ty.index.ty.to_sort());
                let part = elem_of_array(&value, &index, depth);
                self.seq_depth += 1;
                let of_elem = state(self, Place::Child(1), &ty.elem.ty, part);
                self.seq_depth -= 1;
                stated = for_each_index(index, depth, of_elem?);
            }
            Type::Enum(ty) => {
                self.enclosing.push(ty.clone());
                let payloads = self.of_payloads(ty, value, state);
                self.enclosing.pop();
                stated = payloads?;
            }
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
            | Type::Function(_) => {}
        }
        Ok(stated)
    }

    /// [`Self::of_each`] of the payloads of an enum: `forall f. value = C(f) => state(f)` for each
    /// variant.
    fn of_payloads<V: Clone, E>(
        &mut self,
        ty: &EnumType<Closed>,
        value: chc::Term<V>,
        mut state: impl FnMut(
            &mut Self,
            Place,
            &Type<Closed>,
            chc::Term<V>,
        ) -> Result<chc::Formula<V>, E>,
    ) -> Result<chc::Formula<V>, E> {
        let depth = self.enclosing.len() - 1;
        let mut stated = chc::Formula::top();
        for (index, variant) in ty.variants(self.defs).into_iter().enumerate() {
            let mut vars = Vec::new();
            let mut fields = Vec::new();
            let mut of_fields = chc::Formula::top();
            for (field, field_ty) in variant.field_tys.iter().enumerate() {
                let (var, sort) = (enum_payload_var(depth, field), field_ty.to_sort());
                let part = chc::Term::UserQuantifiedVar(sort.clone(), var);
                let place = Place::Field {
                    variant: index,
                    field,
                };
                conjoin(&mut of_fields, state(self, place, field_ty, part.clone())?);
                vars.push((var, sort));
                fields.push(part);
            }
            if !of_fields.is_top() {
                let ctor = chc::Term::datatype_ctor(
                    ty.symbol.clone(),
                    ty.arg_sorts(),
                    variant.ctor,
                    fields,
                );
                let is_variant = chc::Formula::Atom(value.clone().equal_to(ctor));
                conjoin(
                    &mut stated,
                    chc::Formula::forall(vars, is_variant.implies(of_fields)),
                );
            }
        }
        Ok(stated)
    }

    /// The facts of a value in `range` about `value`, where they name the length of an array that is a
    /// const parameter; `None` inside an enum, whose payload has the variables that they bind.
    fn facts_with_unknown_length<V: Clone>(
        &self,
        range: &TypeRange,
        value: chc::Term<V>,
    ) -> Option<chc::Formula<V>> {
        if !range.has_unknown_length() || !self.enclosing.is_empty() {
            return None;
        }
        let mut cx = FactsCx::new(FactsUse::Checked, Some(self.defs));
        cx.stated = StatedFacts::All;
        cx.seq_depth = self.seq_depth;
        let facts = fact_checks(&range.ty, cx)
            .ok()?
            .body
            .subst_var(|v| match v {
                RefinedTypeVar::Value => value.clone(),
                RefinedTypeVar::Existential(_) => unreachable!("a check states no existential"),
                RefinedTypeVar::Free(v) => match v {},
            });
        Some(facts.into_formula())
    }

    /// [`in_ranges_of_instances`], which adds the ranges to `ranges`. The error is an enum that recurs
    /// in its own payload, met there: the enum around it is then in the range of its type as a whole.
    fn instances<V: Clone>(
        &mut self,
        ty: &Type<Closed>,
        generic: &Type<Closed>,
        value: chc::Term<V>,
        ranges: &mut Vec<TypeRange>,
        state: &impl Fn(&Self, &TypeRange, chc::Term<V>) -> chc::Formula<V>,
    ) -> Result<chc::Formula<V>, EnumType<Closed>> {
        if generic.clone().without_unused_widths() == ty.clone().without_unused_widths() {
            return Ok(chc::Formula::top());
        }
        if generic.is_made_as(ty) && self.follows(ty)? {
            let met = ranges.len();
            let parts = self.of_each(ty, value.clone(), |parts, place, ty, value| {
                parts.instances(ty, &place.ty(generic, parts.defs), value, ranges, state)
            });
            match parts {
                Err(enum_ty) if matches!(ty, Type::Enum(ty) if *ty == enum_ty) => {
                    ranges.truncate(met);
                }
                parts => return parts,
            }
        }
        // A type that differs here is what stands for a type parameter, or a projection of one.
        let Some(range) = TypeRange::of(ty, self.defs) else {
            return Ok(chc::Formula::top());
        };
        let formula = state(self, &range, value);
        ranges.push(range);
        Ok(formula)
    }

    /// Whether the parts of a value of type `ty` are followed; the error is an enum met in its own
    /// payload.
    fn follows(&self, ty: &Type<Closed>) -> Result<bool, EnumType<Closed>> {
        let Type::Enum(ty) = ty else {
            return Ok(true);
        };
        if self.enclosing.contains(ty) {
            return Err(ty.clone());
        }
        Ok(!stops_at_enum(&self.enclosing, ty)
            && self.defs.has_enum_def(&ty.symbol)
            && self.defs.knows_payloads(ty))
    }

    /// That each part of `value`, which a run computed, is in the ranges of its type among `ranges`.
    fn computed<V: Clone>(
        &mut self,
        ty: &Type<Closed>,
        value: chc::Term<V>,
        ranges: &HashSet<TypeRange>,
    ) -> chc::Formula<V> {
        let mut stated = chc::Formula::top();
        if let Some(range) = ranges.get(&TypeRange::with_payloads(ty, self.defs)) {
            stated = range.atom(value.clone());
        }
        if self.follows(ty) == Ok(true) {
            let parts = self.of_each(ty, value, |parts, _, ty, value| {
                Ok::<_, std::convert::Infallible>(parts.computed(ty, value, ranges))
            });
            conjoin(&mut stated, parts.unwrap_or_else(|never| match never {}));
        }
        stated
    }
}

/// The ranges that the formulas translated so far bind variables in.
pub type TypeRanges = Rc<RefCell<HashSet<TypeRange>>>;

/// What is stated of a value that a run computed, with the number of ranges it is stated for.
type StatedInRanges = (usize, chc::Formula<RefinedTypeVar<Closed>>);

/// The types of the variables `L` of a body, with the facts that a value which a run computed has:
/// what puts the value of a variable in a range.
#[derive(Debug)]
pub struct ValuesOfRun<L> {
    types: HashMap<L, Type<Closed>>,
    payloads: EnumPayloads,
    ranges: TypeRanges,
    /// What [`Self::in_ranges`] states of a variable.
    stated: RefCell<HashMap<L, StatedInRanges>>,
}

impl<L: Copy + Eq + std::hash::Hash> ValuesOfRun<L> {
    /// The values of variables of the types `types`, whose enums have the payloads `payloads`.
    pub fn new(
        types: impl IntoIterator<Item = (L, Type<Closed>)>,
        payloads: EnumPayloads,
        ranges: TypeRanges,
        defs: &dyn EnumDefProvider,
    ) -> Self {
        let enums = EnumsAtInstance::new(defs, &payloads);
        let types = types.into_iter();
        let types = types.filter(|(_, ty)| TypeRange::of(ty, &enums).is_some());
        ValuesOfRun {
            types: types.collect(),
            payloads,
            ranges,
            stated: RefCell::default(),
        }
    }

    /// Which ranges the value of `var` and its parts are in, with the sort of the value; `None` where
    /// they are in none.
    pub fn in_ranges(
        &self,
        var: L,
        defs: &dyn EnumDefProvider,
    ) -> Option<(chc::Sort, chc::Formula<RefinedTypeVar<Closed>>)> {
        let ranges = self.ranges.borrow();
        if ranges.is_empty() {
            return None;
        }
        let ty = self.types.get(&var)?;
        let mut stated = self.stated.borrow_mut();
        let (of, stated) = stated.entry(var).or_default();
        if *of != ranges.len() {
            let enums = EnumsAtInstance::new(defs, &self.payloads);
            let value = chc::Term::var(RefinedTypeVar::Value);
            *stated = Parts::new(&enums).computed(ty, value, &ranges);
            *of = ranges.len();
        }
        (!stated.is_top()).then(|| (ty.to_sort(), stated.clone()))
    }
}
