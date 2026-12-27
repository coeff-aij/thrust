//! The facts of a value whose type keeps the lengths of its arrays.
//!
//! The model of an array is a sequence, whose sort says nothing of its length. The types here are
//! those that [`crate::refine::ArrayLengthTypes`] builds, which keep the length of every array.

use std::collections::HashMap;

use super::{
    fact_checks, seq_len_atom, Closed, EnumDatatypeDef, EnumDefProvider, EnumType, EnumVariant,
    FactsCx, FactsUse, FunctionParamIdx, RefinedType, RefinedTypeVar, Refinement, StatedFacts,
    Type, TypeRange,
};
use crate::chc;

/// The length that an array type fixes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArrayLen {
    Known(u64),
    /// That of a const which has no value here, a const parameter: this variable stands for it,
    /// wherever the const is met. Only [`crate::refine::ArrayLengthTypes`] makes one.
    Unknown(chc::UserQuantifiedVarId),
}

impl ArrayLen {
    pub fn known(self) -> Option<u64> {
        match self {
            ArrayLen::Known(len) => Some(len),
            ArrayLen::Unknown(_) => None,
        }
    }

    pub fn to_term<V>(self) -> chc::Term<V> {
        match self {
            ArrayLen::Known(len) => chc::Term::int(len),
            ArrayLen::Unknown(var) => chc::Term::UserQuantifiedVar(chc::Sort::int(), var),
        }
    }
}

/// The types of the fields of each variant of an enum type.
type VariantFieldTys = Vec<Vec<Type<Closed>>>;

/// The types of the fields of each enum type met, by variant, at its instance. The definition of an
/// enum has them over its own parameters, where an associated type or a const parameter does not
/// say which array it is.
#[derive(Debug, Clone, Default)]
pub struct EnumPayloads {
    /// `None` when two Rust types of this one type have payloads of other lengths.
    variants: HashMap<EnumType<Closed>, Option<VariantFieldTys>>,
    /// Whether the payloads of some instance are not here, or are `None`.
    incomplete: bool,
}

impl EnumPayloads {
    pub fn insert(&mut self, ty: EnumType<Closed>, field_tys: VariantFieldTys) {
        match self.variants.get(&ty) {
            Some(Some(known)) if *known == field_tys => {}
            Some(_) => {
                self.incomplete = true;
                self.variants.insert(ty, None);
            }
            None => {
                self.variants.insert(ty, Some(field_tys));
            }
        }
    }

    pub fn set_incomplete(&mut self) {
        self.incomplete = true;
    }

    pub fn is_incomplete(&self) -> bool {
        self.incomplete
    }

    /// Whether each instance in `other` has the same payloads here.
    pub fn includes(&self, other: &Self) -> bool {
        let mut others = other.variants.iter();
        !other.incomplete && others.all(|(ty, field_tys)| self.variants.get(ty) == Some(field_tys))
    }
}

/// `defs` with the payloads at the instances in `payloads`: what the facts of a type that keeps the
/// lengths of its arrays are read with.
#[derive(Clone, Copy)]
pub struct EnumsAtInstance<'a> {
    defs: &'a dyn EnumDefProvider,
    payloads: &'a EnumPayloads,
}

impl EnumDefProvider for EnumsAtInstance<'_> {
    fn enum_def(&self, name: &chc::DatatypeSymbol) -> EnumDatatypeDef {
        self.defs.enum_def(name)
    }

    fn has_enum_def(&self, name: &chc::DatatypeSymbol) -> bool {
        self.defs.has_enum_def(name)
    }

    fn variants(&self, ty: &EnumType<Closed>) -> Vec<EnumVariant> {
        let mut variants = self.defs.variants(ty);
        if let Some(Some(field_tys)) = self.payloads.variants.get(ty) {
            for (variant, field_tys) in variants.iter_mut().zip(field_tys) {
                variant.field_tys = field_tys.clone();
            }
        }
        variants
    }

    fn knows_payloads(&self, ty: &EnumType<Closed>) -> bool {
        matches!(self.payloads.variants.get(ty), Some(Some(_)))
    }
}

/// `ty` without the boxes and shared references around it. [`chc::passes::unbox`] drops them, so a
/// formula reads what they hold in their place: a field, whose type is boxed, for one.
fn unboxed(mut ty: &Type<Closed>) -> &Type<Closed> {
    while let Type::Pointer(pointer) = ty {
        if pointer.is_mut() {
            break;
        }
        ty = &pointer.elem.ty;
    }
    ty
}

impl<'a> EnumsAtInstance<'a> {
    pub fn new(defs: &'a dyn EnumDefProvider, payloads: &'a EnumPayloads) -> Self {
        EnumsAtInstance { defs, payloads }
    }
}

/// States facts of one kind of the values of types that keep the lengths of their arrays.
pub struct FactsAtInstance<'a> {
    enums: EnumsAtInstance<'a>,
    stated: StatedFacts,
}

impl<'a> FactsAtInstance<'a> {
    /// The lengths of all the arrays in a value.
    pub fn array_lengths(defs: &'a dyn EnumDefProvider, payloads: &'a EnumPayloads) -> Self {
        FactsAtInstance {
            enums: EnumsAtInstance::new(defs, payloads),
            stated: StatedFacts::ArrayLengths,
        }
    }

    /// The other facts of a value of `ty` that a binding of it, of type `binding`, goes without
    /// ([`StatedFacts::RangesBeyondBinding`]): the ranges of the integers in an enum's payload when
    /// [`super::check_overflow_mode`] is off, and those of the integers and the code points of the
    /// `char`s in the elements of a model `Array`. All ranges where `ty` says more than `binding`: a
    /// model has integers without the width of the type.
    pub fn ranges_beyond_binding(
        defs: &'a dyn EnumDefProvider,
        payloads: &'a EnumPayloads,
        ty: &Type<Closed>,
        binding: &Type<Closed>,
    ) -> Self {
        let mut facts = FactsAtInstance {
            enums: EnumsAtInstance::new(defs, payloads),
            stated: StatedFacts::Ranges,
        };
        if facts.assumed(ty) == facts.assumed(binding) {
            facts.stated = StatedFacts::RangesBeyondBinding;
        }
        facts
    }

    /// The facts of a value of `ty`, as an assumption.
    pub fn assumed(&self, ty: &Type<Closed>) -> Refinement<Closed> {
        let mut cx = FactsCx::new(FactsUse::Assumed, Some(&self.enums));
        cx.stated = self.stated;
        RefinedType::unrefined(ty.clone()).facts(&mut cx)
    }

    /// The facts as an obligation, as [`super::type_fact_checks`] states those of a value's binding;
    /// the enum whose payloads no finite formula follows, if there is one.
    pub fn checks(&self, ty: &Type<Closed>) -> Result<Refinement<Closed>, Type<Closed>> {
        let mut cx = FactsCx::new(FactsUse::Checked, Some(&self.enums));
        cx.stated = self.stated;
        fact_checks(ty, cx)
    }

    /// [`Self::checks`], where an enum whose payloads no finite formula follows is in the range of
    /// its type ([`TypeRange`]), one of those returned.
    pub fn checks_in_ranges(&self, ty: &Type<Closed>) -> (Refinement<Closed>, Vec<TypeRange>) {
        let mut cx = FactsCx::new(FactsUse::Checked, Some(&self.enums));
        cx.stated = self.stated;
        cx.ranges = Some(Vec::new());
        let checks = RefinedType::unrefined(ty.clone()).facts(&mut cx);
        (checks, cx.ranges.unwrap_or_default())
    }

    /// `self` for a field of an enum's payload, where a binding goes without the range of an integer
    /// when [`super::check_overflow_mode`] is off.
    fn in_payload(&self) -> Self {
        let binding_has_ranges = super::check_overflow_mode() != super::IntRange::Off;
        let stated = match self.stated {
            StatedFacts::RangesBeyondBinding if !binding_has_ranges => StatedFacts::Ranges,
            stated => stated,
        };
        FactsAtInstance {
            enums: self.enums,
            stated,
        }
    }

    /// What gives the value of `term`, of type `ty`, its facts where no finite formula states them:
    /// the facts of the parts of `term` that it computes. A part taken from a variable, of the
    /// types `params`, has them when its type there is that of the part, with the same lengths.
    /// `None` when a part is neither taken from a variable nor made of such parts.
    pub fn term_checks(
        &self,
        term: &chc::Term<FunctionParamIdx>,
        ty: &Type<Closed>,
        params: &[Option<Type<Closed>>],
    ) -> Option<chc::Formula<FunctionParamIdx>> {
        use chc::{Function, Term};
        if self.enums.payloads.incomplete {
            // Equal types may have other lengths.
            return None;
        }
        let ty = unboxed(ty);
        if let Term::Box(part) = term {
            return self.term_checks(part, ty, params);
        }
        let taken_ty = self.ty_of_part(term, params);
        if taken_ty.as_ref() == Some(ty) {
            return Some(chc::Formula::top());
        }
        if let Ok(checks) = self.checks(ty) {
            let facts = checks.body.subst_var(|v| match v {
                RefinedTypeVar::Value => term.clone(),
                RefinedTypeVar::Existential(_) => unreachable!("a check states no existential"),
                RefinedTypeVar::Free(v) => match v {},
            });
            return Some(facts.into_formula());
        }
        let all_of = |facts: &Self, parts: Vec<(&Term<FunctionParamIdx>, &Type<Closed>)>| {
            parts
                .into_iter()
                .try_fold(chc::Formula::top(), |checks, (part, ty)| {
                    Some(checks.and(facts.term_checks(part, ty, params)?))
                })
        };
        let all = |parts| all_of(self, parts);
        match (term, ty) {
            (Term::App(Function::ITE, args), _) => {
                let when = |holds: bool, part| {
                    let case = args[0].clone().equal_to(Term::bool(holds));
                    Some(chc::Formula::Atom(case).implies(self.term_checks(part, ty, params)?))
                };
                Some(when(true, &args[1])?.and(when(false, &args[2])?))
            }
            (Term::App(Function::SEQ_NTH, args), _) => {
                // An element has them where there is one: outside the length it is any value.
                let seq = Type::Seq {
                    elem: Box::new(RefinedType::unrefined(ty.clone())),
                    fixed_len: None,
                };
                let (index, len) = (args[1].clone(), args[0].clone().seq_len());
                let lower = Term::int(0).le(index.clone());
                let in_bounds = lower.and(index.lt(len));
                let in_bounds = chc::Formula::Atom(in_bounds.equal_to(Term::bool(true)));
                Some(in_bounds.and(self.term_checks(&args[0], &seq, params)?))
            }
            (Term::Tuple(parts), Type::Tuple(ty)) => all(parts
                .iter()
                .zip(ty.elems.iter().map(|elem| &elem.ty))
                .collect()),
            (Term::Mut(current, final_), Type::Pointer(ty)) => {
                all(vec![(&**current, &ty.elem.ty), (&**final_, &ty.elem.ty)])
            }
            (Term::DatatypeCtor(_, ctor, parts), Type::Enum(ty)) => {
                if !self.enums.knows_payloads(ty) {
                    return None;
                }
                let variants = ty.variants(&self.enums);
                let variant = variants.iter().find(|variant| variant.ctor == *ctor)?;
                let fields = parts.iter().zip(&variant.field_tys).collect();
                all_of(&self.in_payload(), fields)
            }
            (_, Type::Seq { elem, fixed_len }) => {
                let seq = Type::Seq {
                    elem: elem.clone(),
                    fixed_len: None,
                };
                let elems_taken =
                    matches!(&taken_ty, Some(Type::Seq { elem: taken, .. }) if taken == elem);
                let elems = match term {
                    _ if elems_taken => chc::Formula::top(),
                    Term::SeqEmpty(_) => chc::Formula::top(),
                    Term::App(Function::SEQ_UNIT, args) => all(vec![(&args[0], &elem.ty)])?,
                    Term::App(Function::SEQ_CONCAT, args) => {
                        all(args.iter().map(|arg| (arg, &seq)).collect())?
                    }
                    Term::App(Function::SEQ_EXTRACT, args) => all(vec![(&args[0], &seq)])?,
                    Term::App(Function::SEQ_STORE, args) => {
                        all(vec![(&args[0], &seq), (&args[2], &elem.ty)])?
                    }
                    _ => return None,
                };
                Some(match fixed_len {
                    Some(len) => elems.and(chc::Formula::Atom(seq_len_atom(*len, term.clone()))),
                    None => elems,
                })
            }
            _ => None,
        }
    }

    /// The type of `term` when it is a variable, of the types `params`, or a part that its type
    /// gives: a field, what a pointer points to, or the payload of an enum, which a formula reads
    /// under the test of its variant. It is [`unboxed`].
    fn ty_of_part(
        &self,
        term: &chc::Term<FunctionParamIdx>,
        params: &[Option<Type<Closed>>],
    ) -> Option<Type<Closed>> {
        use chc::Term;
        let ty = match term {
            Term::Var(param) => params.get(param.as_usize())?.clone(),
            Term::BoxCurrent(whole) => self.ty_of_part(whole, params),
            Term::MutCurrent(whole) | Term::MutFinal(whole) => {
                match self.ty_of_part(whole, params)? {
                    Type::Pointer(ty) => Some(ty.elem.ty),
                    _ => None,
                }
            }
            Term::TupleProj(whole, index) => match self.ty_of_part(whole, params)? {
                Type::Tuple(ty) => Some(ty.elems.get(*index)?.ty.clone()),
                _ => None,
            },
            Term::DatatypeSelector(selector, whole) => match self.ty_of_part(whole, params)? {
                Type::Enum(ty) if self.enums.knows_payloads(&ty) => {
                    let variants = ty.variants(&self.enums);
                    let variant = variants.iter().find(|v| v.ctor == selector.ctor)?;
                    variant.field_tys.get(selector.index).cloned()
                }
                _ => None,
            },
            _ => None,
        };
        ty.map(|ty| unboxed(&ty).clone())
    }
}
