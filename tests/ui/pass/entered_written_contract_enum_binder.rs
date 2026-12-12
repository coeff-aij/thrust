//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_VERIFY_ONLY=callee

// `callee`'s written precondition calls a predicate whose body binds an `Option<u64>`, whose
// payload's `0 <=` is stated by an invariant predicate the analysis defines once it is used.
// Entered from `caller`, outside `THRUST_VERIFY_ONLY` and trusted for its contract, `callee`
// keeps its written precondition: it is not asked to hold of every argument.
use thrust_models::forall;

#[thrust_macros::predicate]
fn small(x: u64) -> bool {
    x < 10 && forall(|o: Option<u64>| match o {
        Some(n) => n != x || n < 10,
        None => true,
    })
}

#[thrust_macros::requires(small(x))]
#[thrust_macros::ensures(result < 11)]
fn callee(x: u64) -> u64 {
    x + 1
}

#[thrust_macros::ensures(result < 11)]
fn caller() -> u64 {
    callee(3)
}

fn main() {
    caller();
}
