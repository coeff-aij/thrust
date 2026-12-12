//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A `usize` binder ranges over the values `>= 0` only: with `x` negative, no value of `m` meets
// `nat_bound`'s precondition, and the use says nothing of `x` (`pass/lemma_forall.rs` requires
// `x >= 0`).

#[thrust_macros::predicate]
#[thrust::opaque]
fn nonneg(x: thrust_models::model::Int) -> bool {
    x >= 0
}

#[thrust::reveal]
#[thrust_macros::lemma]
#[thrust_macros::requires(x <= n && n <= x)]
#[thrust_macros::ensures(nonneg(x))]
fn nat_bound(n: usize, x: i64) {}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(nonneg(x))]
fn any_sign(x: i64) {
    thrust_macros::use_lemma!(forall(|m: usize| nat_bound(m, x)));
}

fn main() {
    any_sign(-1);
}
