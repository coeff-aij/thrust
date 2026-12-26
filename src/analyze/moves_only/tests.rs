use rustc_middle::ty::TypingEnv;

use super::first_copy;
use crate::analyze::test_mir::with_optimized_mir;

/// The optimized MIR as Thrust reads it, without inlining, before it turns passes off.
const OPTIMIZED: [&str; 2] = ["-Copt-level=2", "-Zinline-mir=no"];

/// The struct that holds the reborrow of `x` is passed on after a write through it.
const FIELD: &str = "
pub struct P<'a> { r: &'a mut i64 }
fn g(p: P<'_>) { *p.r = 5; }
pub fn test(x: &mut i64) { let p = P { r: x }; *p.r += 1; g(p); }
";

/// The place of the `&mut` is read twice, once for each use.
const READ_AND_WRITTEN: &str = "pub fn test(p: &mut &mut i64) { **p += 1; }";

/// The copied value is a `Box` that holds a `&mut`.
const BOX_IN_ENUM: &str = "
pub fn test(x: Option<Box<&mut i64>>) { let y = x; if let Some(b) = y { let r = *b; *r = 5; } }
";

#[test]
fn finds_the_copies_of_the_optimizations() {
    for source in [FIELD, READ_AND_WRITTEN, BOX_IN_ENUM] {
        with_optimized_mir(&OPTIMIZED, source, "test", move |tcx, body| {
            let copy = first_copy(tcx, TypingEnv::fully_monomorphized(), &body);
            assert!(copy.is_some(), "{source}");
        });
    }
}

#[test]
fn passes_a_copy_of_a_shared_reference() {
    let source = "pub fn test(x: &i64) -> (&i64, &i64) { (x, x) }";
    with_optimized_mir(&OPTIMIZED, source, "test", |tcx, body| {
        let copy = first_copy(tcx, TypingEnv::fully_monomorphized(), &body);
        assert_eq!(copy, None);
    });
}
