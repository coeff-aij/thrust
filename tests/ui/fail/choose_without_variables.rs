//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/choose_without_variables.rs`: the sequence is longer than the array.

use thrust_models::{
    exists,
    model::{Int, Seq},
};

fn main() {
    let array = thrust_macros::choose!(|| -> [i64; 2] { exists(|s: Seq<Int>| s.len() == 3) });
    let letter = thrust_macros::choose!(|| -> char { exists(|c: char| c == 'a') });
}
