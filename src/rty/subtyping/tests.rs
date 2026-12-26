use super::*;
use crate::rty::{ArrayLen, Closed, PointerType, RefinedTypeVar, Refinement, TupleType};

fn value() -> chc::Term<RefinedTypeVar<Closed>> {
    chc::Term::var(RefinedTypeVar::Value)
}

fn nonnegative(term: chc::Term<RefinedTypeVar<Closed>>) -> Refinement {
    term.ge(chc::Term::int(0))
        .equal_to(chc::Term::bool(true))
        .into()
}

fn tuple(first: RefinedType, second: RefinedType) -> RefinedType {
    RefinedType::unrefined(Type::Tuple(TupleType {
        elems: vec![first, second],
    }))
}

fn check_subtype(got: &RefinedType, expected: &RefinedType) -> Result<(), chc::CheckSatError> {
    let mut system = chc::System::default();
    for clause in chc::ClauseBuilder::default().relate_sub_refined_type(got, expected) {
        system.push_clause(clause);
    }
    let options = chc::passes::Options::from_env();
    system.solve_with(chc::Requests::default(), &options).result
}

#[test]
fn tuple_refinement_positions_are_equivalent() {
    let int = RefinedType::unrefined(Type::Int(None));
    let nested = tuple(
        RefinedType::new(Type::Int(None), nonnegative(value())),
        int.clone(),
    );
    let mut outer = tuple(int.clone(), int);
    outer.refinement = nonnegative(value().tuple_proj(0));

    check_subtype(&outer, &nested).unwrap();
    check_subtype(&nested, &outer).unwrap();
}

#[test]
fn tuple_relations_can_prove_element_refinements() {
    let int = RefinedType::unrefined(Type::Int(None));
    let nested = tuple(
        int.clone(),
        RefinedType::new(Type::Int(None), nonnegative(value())),
    );
    let mut outer = tuple(int.clone(), int);
    outer.refinement = nonnegative(value().tuple_proj(0));
    outer.refinement.push_conj(
        value()
            .tuple_proj(1)
            .ge(value().tuple_proj(0))
            .equal_to(chc::Term::bool(true))
            .into(),
    );

    check_subtype(&outer, &nested).unwrap();
    assert!(matches!(
        check_subtype(&nested, &outer),
        Err(chc::CheckSatError::Unsat)
    ));
}

#[test]
fn nested_tuples_preserve_projection_paths() {
    let int = RefinedType::unrefined(Type::Int(None));
    let nested = tuple(
        tuple(
            int.clone(),
            RefinedType::new(Type::Int(None), nonnegative(value())),
        ),
        int.clone(),
    );
    let mut outer = tuple(tuple(int.clone(), int.clone()), int);
    outer.refinement = nonnegative(value().tuple_proj(0).tuple_proj(1));

    check_subtype(&outer, &nested).unwrap();
    check_subtype(&nested, &outer).unwrap();
    outer.refinement = nonnegative(value().tuple_proj(1));
    assert!(matches!(
        check_subtype(&outer, &nested),
        Err(chc::CheckSatError::Unsat)
    ));
}

#[test]
fn mutable_pointee_refinements_are_facts_about_both_values() {
    let pointer = RefinedType::unrefined(Type::Pointer(PointerType {
        kind: PointerKind::Ref(RefKind::Mut),
        elem: Box::new(RefinedType::new(Type::Int(None), nonnegative(value()))),
    }));
    let mut refined = pointer.clone();
    refined.refinement = nonnegative(value().mut_current());
    refined
        .refinement
        .push_conj(nonnegative(value().mut_final()));

    check_subtype(&pointer, &refined).unwrap();
    check_subtype(&refined, &pointer).unwrap();
}

/// The content of a mutable reference is an invariant both the lender and the borrower rely on,
/// so a refinement of the reference's current and final values does not replace it.
#[test]
fn mutable_reference_invariants_cannot_be_replaced_by_outer_refinements() {
    let kind = PointerKind::Ref(RefKind::Mut);
    let nested = RefinedType::unrefined(Type::Pointer(PointerType {
        kind,
        elem: Box::new(RefinedType::new(Type::Int(None), nonnegative(value()))),
    }));
    let outer = RefinedType::new(
        Type::Pointer(PointerType::new(kind, Type::Int(None))),
        nested.formula(),
    );

    assert!(matches!(
        check_subtype(&nested, &outer),
        Err(chc::CheckSatError::Unsat)
    ));
    assert!(matches!(
        check_subtype(&outer, &nested),
        Err(chc::CheckSatError::Unsat)
    ));
}

/// The content of an owned pointer or a shared reference is a value nobody else writes, so a
/// refinement of it is the same as the refinement of the pointer that states it of the content.
#[test]
fn owned_and_shared_content_refinements_are_refinements_of_the_pointer() {
    for kind in [PointerKind::Own, PointerKind::Ref(RefKind::Immut)] {
        let nested = RefinedType::unrefined(Type::Pointer(PointerType {
            kind,
            elem: Box::new(RefinedType::new(Type::Int(None), nonnegative(value()))),
        }));
        let outer = RefinedType::new(
            Type::Pointer(PointerType::new(kind, Type::Int(None))),
            nested.formula(),
        );

        check_subtype(&nested, &outer).unwrap();
        check_subtype(&outer, &nested).unwrap();
    }
}

/// No enum is registered: the element types below hold none.
struct NoEnums;

impl EnumDefProvider for NoEnums {
    fn enum_def(&self, name: &chc::DatatypeSymbol) -> crate::rty::EnumDatatypeDef {
        panic!("no enum {name:?} is registered")
    }

    fn has_enum_def(&self, _name: &chc::DatatypeSymbol) -> bool {
        false
    }
}

fn seq(elem: Type<Closed>) -> Type<Closed> {
    Type::Seq {
        elem: Box::new(RefinedType::unrefined(elem)),
        fixed_len: None,
    }
}

#[test]
fn sequence_of_signed_entering_unsigned_elements_is_checked() {
    let got = seq(Type::Int(None));
    let expected = seq(Type::UInt(None));
    assert!(!int_range_facts(&got, &expected, Some(&NoEnums)).is_top());
}

#[test]
fn sequence_of_tuples_with_a_signed_field_entering_unsigned_fields_is_checked() {
    let got = seq(tuple(
        RefinedType::unrefined(Type::Int(None)),
        RefinedType::unrefined(Type::UInt(None)),
    )
    .ty);
    let expected = seq(tuple(
        RefinedType::unrefined(Type::UInt(None)),
        RefinedType::unrefined(Type::UInt(None)),
    )
    .ty);
    assert!(!int_range_facts(&got, &expected, Some(&NoEnums)).is_top());
}

#[test]
fn sequence_entering_elements_without_facts_needs_no_check() {
    let got = seq(Type::UInt(None));
    let expected = seq(Type::Int(None));
    assert!(int_range_facts(&got, &expected, Some(&NoEnums)).is_top());
}

fn holds(got: &Type<Closed>, expected: &Type<Closed>) -> bool {
    has_facts_of(got, expected, None)
}

fn mut_ref(elem: Type<Closed>) -> Type<Closed> {
    PointerType::mut_to(elem).into()
}

#[test]
fn a_signed_integer_lacks_the_facts_of_an_unsigned_one() {
    let (int, uint) = (|| Type::Int(Some(64)), || Type::UInt(None));
    assert!(!holds(&int(), &uint()));
    assert!(!holds(&mut_ref(int()), &mut_ref(uint())));
    assert!(!holds(&seq(int()), &seq(uint())));
    assert!(holds(&Type::<Closed>::UInt(Some(64)), &uint()));
    assert!(holds(&uint(), &Type::<Closed>::Int(None)));
}

#[test]
fn a_vector_lacks_the_length_of_an_array() {
    let array: Type<Closed> = Type::Seq {
        elem: Box::new(RefinedType::unrefined(Type::Int(None))),
        fixed_len: Some(ArrayLen::Known(2)),
    };
    let vector = seq(Type::Int(None));
    assert!(!holds(&vector, &array));
    assert!(holds(&array, &vector));
    assert!(holds(&array, &array));
}

#[test]
fn a_type_takes_over_the_facts_of_another() {
    let array = |elem: Type<Closed>| Type::Seq {
        elem: Box::new(RefinedType::unrefined(elem)),
        fixed_len: Some(ArrayLen::Known(2)),
    };
    let (int, uint) = (|| Type::Int(None), || Type::UInt(None));
    assert_eq!(seq(uint()).with_facts_of(&array(int())), array(uint()));
    assert_eq!(array(int()).with_facts_of(&seq(uint())), array(uint()));
    assert_eq!(
        mut_ref(seq(int())).with_facts_of(&mut_ref(seq(int()))),
        mut_ref(seq(int()))
    );
}

#[test]
fn an_integer_lacks_the_facts_of_a_char() {
    assert!(!holds(
        &Type::<Closed>::UInt(Some(32)),
        &Type::<Closed>::Char
    ));
    assert!(holds(&Type::<Closed>::Char, &Type::<Closed>::Int(None)));
}

fn boxed_tuple(elems: Vec<Type<Closed>>) -> Type<Closed> {
    let elems = elems.into_iter().map(|elem| PointerType::own(elem).into());
    TupleType::new(elems.collect()).into()
}

#[test]
fn a_model_of_another_form_is_met_when_it_states_nothing() {
    let (int, uint) = (|| Type::Int(None), || Type::UInt(None));
    let fields = || boxed_tuple(vec![uint(), uint()]);
    assert!(holds(&fields(), &int()));
    assert!(holds(&fields(), &seq(int())));
    assert!(!holds(&fields(), &uint()));
    assert!(!holds(&fields(), &seq(uint())));
    // At any depth.
    assert!(!holds(
        &boxed_tuple(vec![int()]),
        &boxed_tuple(vec![fields()])
    ));
    assert!(!holds(&boxed_tuple(vec![uint()]), &uint()));
    // Of the same form, place by place.
    assert!(holds(&fields(), &boxed_tuple(vec![int(), uint()])));
    assert!(!holds(&boxed_tuple(vec![uint(), int()]), &fields()));
}
