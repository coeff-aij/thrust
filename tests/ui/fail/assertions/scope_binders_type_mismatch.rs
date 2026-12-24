//@compile-flags: -C debug-assertions=off
// A binder `#[thrust_macros::context]` fills has the type of the declaration it sees; where a
// variable it does not see shadows that one, as one a `macro_rules!` call declares, a different
// type is an error.

macro_rules! declare_u8 {
    ($x:ident) => {
        let $x: u8 = 2;
    };
}

// The error is reported at the attribute, which the formula's expansion is spanned by.
#[thrust_macros::context] //~ ERROR: proof_assert! gives `x` the type `i64`, but it has the type `u8` here
fn macro_shadow_other_type(n: i64) {
    let x: i64 = n;
    declare_u8!(x);
    thrust_macros::proof_assert!(x == 2);
}

fn main() {}
