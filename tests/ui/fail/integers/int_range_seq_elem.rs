//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::ensures;
use thrust_models::model::Int;
// The twin of `pass/integers/int_range_seq_elem.rs`: an element of a `Vec<u64>` may be `2^64 - 1`.
use thrust_models::forall;

#[ensures(forall(|i: Int| (0 <= i && i < (*v).len()) ==> (*v)[i] < 18446744073709551615u128))]
fn words_below(v: &Vec<u64>) {}

fn main() {}
