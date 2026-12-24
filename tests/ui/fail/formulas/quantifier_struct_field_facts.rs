//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/formulas/quantifier_struct_field_facts.rs`: a struct whose fields are all `0`
// is a value of the type, so the sum is not always `> 0`.
use thrust_macros::ensures;
use thrust_models::forall;

#[derive(Clone, Copy)]
struct Size {
    raw: u64,
}

#[derive(Clone, Copy)]
struct Layout {
    size: Size,
    pow2: u64,
}

#[ensures(forall(|x: Layout| 2 * x.pow2 + x.size.raw > 0))]
fn weights() {}

fn main() {}
