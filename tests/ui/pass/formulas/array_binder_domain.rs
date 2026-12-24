//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A binder of an array type ranges over the arrays of that length, as the type's values do.
use thrust_macros::{ensures, requires};
use thrust_models::{exists, forall};

#[requires(true)]
#[ensures(forall(|a: [i64; 2]| a.len() == 2))]
fn all_have_len() {}

#[requires(true)]
#[ensures(exists(|a: [i64; 2]| a.len() == 2))]
fn some_has_len() {}

#[thrust::trusted]
#[requires(true)]
#[ensures(forall(|a: [i64; 2]| a.len() == 2))]
fn arrays_have_len_two() {
    unimplemented!()
}

#[requires(v.len() > 5)]
#[ensures(true)]
fn read(v: &[i64]) -> i64 {
    arrays_have_len_two();
    v[5]
}

fn main() {}
