//@compile-flags: -C debug-assertions=off
// A formula that names a variable without a binder for it takes the variable's type from its
// declaration; a declaration that does not write the type is an error, also when it shadows a
// typed one, and a name that is no variable is rustc's.

fn unknown_name(x: i64) {
    thrust_macros::proof_assert!(x == y); //~ ERROR: cannot find value `y`
}

fn untyped(n: i64) {
    let i = n + 1;
    thrust_macros::proof_assert!(i == n + 1); //~ ERROR: whose declaration here does not write its type
}

fn shadowing_untyped(n: i64) {
    let x: i64 = n;
    let x = x + 1;
    thrust_macros::proof_assert!(x == n + 1); //~ ERROR: whose declaration here does not write its type
}

fn pattern(p: (i64, i64)) {
    let (a, _) = p;
    thrust_macros::proof_assert!(a == p.0); //~ ERROR: whose declaration here does not write its type
}

fn main() {}
