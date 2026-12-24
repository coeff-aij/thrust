//! The attributes on a closure expression that are clauses of `closure!`, the rule for the
//! attribute names Thrust reads on expressions, and when a closure's clauses are typed by
//! inference. The driver's loader puts `#[thrust_macros::context]` on the hosts of exactly the
//! closures `thrust-macros` expands, and on the generic hosts of those whose clauses are typed by
//! inference, which need the `Model` bounds the attribute adds.

use crate::names::CLOSURE_CLAUSE_ATTRS;

/// The name of an attribute Thrust reads by name where it is written on an expression: a bare
/// name, taken to be ours, or one under `thrust_macros::` (`::thrust_macros::` included).
pub fn own_attribute_name(attr: &syn::Attribute) -> Option<&syn::Ident> {
    let path = attr.path();
    match path.segments.len() {
        1 if path.leading_colon.is_none() => Some(&path.segments[0].ident),
        2 if path.segments[0].ident == "thrust_macros" => Some(&path.segments[1].ident),
        _ => None,
    }
}

/// The clause an attribute on a closure expression stands for, or `None` for another attribute:
/// `thrust_macros::requires` or a bare `requires`, which is taken to be ours.
pub fn clause_of_attribute(attr: &syn::Attribute) -> Option<&'static str> {
    let name = own_attribute_name(attr)?;
    CLOSURE_CLAUSE_ATTRS
        .iter()
        .find(|(written, _)| name == written)
        .map(|(_, clause)| *clause)
}

/// Whether `closure` leaves a parameter type, or with an `ensures` clause its return type, to
/// inference, so that its clauses cannot be items of their own: they are typed by inference in
/// the closure's body, that is, in its host function.
pub fn leaves_types_to_inference(closure: &syn::ExprClosure, has_ensures: bool) -> bool {
    let untyped_param = closure
        .inputs
        .iter()
        .any(|param| !matches!(param, syn::Pat::Type(_)));
    let untyped_result = has_ensures && matches!(closure.output, syn::ReturnType::Default);
    untyped_param || untyped_result
}
