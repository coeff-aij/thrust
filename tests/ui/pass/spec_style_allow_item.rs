//@check-pass
//@compile-flags: -Adead_code -Aunused
// An `#[allow]` of a spec-style lint on a function reaches the formulas its annotations
// generate next to it: its contract, written before or after the `#[allow]`, and its refinement
// types; one on a predicate or a logic function reaches its body.
#![deny(thrust::negated_implication)]

#[allow(thrust::negated_implication)]
#[thrust_macros::requires(!(x > 0) || x >= 1)]
#[thrust_macros::ensures(!(result > 0) || result >= 1)]
fn allowed_before(x: i64) -> i64 {
    x
}

#[thrust_macros::requires(!(x > 0) || x >= 1)]
#[allow(thrust::negated_implication, reason = "written as a disjunction")]
fn allowed_after(x: i64) {}

#[allow(thrust::negated_implication)]
#[thrust_macros::param(n: { v: i64 | !(v > 0) || v >= 1 })]
fn refined(n: i64) {}

#[thrust_macros::predicate]
#[allow(thrust::negated_implication)]
fn positive_then(x: i64, y: i64) -> bool {
    !(x > 0) || y > 0
}

#[allow(thrust::negated_implication)]
#[thrust_macros::logic]
fn pick(x: i64, y: i64) -> i64 {
    if !(x > 0) || y > 0 { x } else { y }
}

fn main() {}
