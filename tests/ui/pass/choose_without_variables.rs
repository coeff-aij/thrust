//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `choose!` may name no variable, also where the facts of its type are checked: the length of an
// array, the code points of a `char`.

use thrust_models::{
    exists,
    model::{Int, Seq},
};

fn main() {
    let array = thrust_macros::choose!(|| -> [i64; 2] { exists(|s: Seq<Int>| s.len() == 2) });
    let letter = thrust_macros::choose!(|| -> char { exists(|c: char| c == 'a') });
}
