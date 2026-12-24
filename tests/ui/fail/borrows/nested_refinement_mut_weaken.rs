//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// Through the returned reference a caller may write a value that breaks the refinement of `x`. With
// the same refinement on both sides the function is accepted: `identity` in
// `pass/borrows/nested_refinement_mut.rs`.
use thrust_macros::{param, ret};
#[param(x: &mut { v: i32 | v >= 0 })]
#[ret(&mut { v: i32 | true })]
fn weaken(x: &mut i32) -> &mut i32 {
    x
}

fn main() {}
