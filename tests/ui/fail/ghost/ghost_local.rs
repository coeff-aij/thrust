//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ghost, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(s.len() == 1)]
fn expect_len_one(s: Ghost<Seq<Int>>) {
    let _ = s;
}

fn main() {
    let x: i64 = 3;
    let s = ghost!(|x: i64| -> Seq<Int> { Seq::singleton(x).push(x) });
    expect_len_one(s);
}
