// The attributes on a closure expression that are clauses of `closure!`, and the rule for the
// attribute names this crate reads on expressions. This file is a module
// of thrust-macros and is included by the driver's loader (`src/context_inject.rs`), so that the
// loader puts `#[thrust_macros::context]` on the hosts of exactly the closures this crate expands
// (a proc-macro crate exports only macros).

/// The attributes that give a closure expression a clause, by the name they are written with and
/// the clause of `closure!` they stand for (`hist_inv` is the name of a function-like macro, so
/// its attribute is `closure_hist_inv`).
const CLAUSE_ATTRIBUTES: [(&str, &str); 4] = [
    ("requires", "requires"),
    ("ensures", "ensures"),
    ("captures", "captures"),
    ("closure_hist_inv", "hist_inv"),
];

/// The name of an attribute this crate reads by name where it is written on an expression: a bare
/// name, taken to be ours, or one under `thrust_macros::` (`::thrust_macros::` included).
pub(crate) fn own_attribute_name(attr: &syn::Attribute) -> Option<&syn::Ident> {
    let path = attr.path();
    match path.segments.len() {
        1 if path.leading_colon.is_none() => Some(&path.segments[0].ident),
        2 if path.segments[0].ident == "thrust_macros" => Some(&path.segments[1].ident),
        _ => None,
    }
}

/// The clause an attribute on a closure expression stands for, or `None` for another attribute:
/// `thrust_macros::requires` or a bare `requires`, which is taken to be ours.
pub(crate) fn clause_of_attribute(attr: &syn::Attribute) -> Option<&'static str> {
    let name = own_attribute_name(attr)?;
    CLAUSE_ATTRIBUTES
        .iter()
        .find(|(written, _)| name == written)
        .map(|(_, clause)| *clause)
}
