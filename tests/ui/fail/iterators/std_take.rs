//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `for` over std's `Take`: it hands out at most `n` items.
// Fail twin: `take(3)` can hand out three items.
use core::iter::Take;
use core::slice::Iter;
use thrust_macros::{ensures, requires};
use thrust_models::FnParam;
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(true)]
#[ensures(result < 3)]
fn count_first_three(v: &Vec<i64>) -> usize {
    let mut c = 0;
    for _x in v.iter().take(3) {
        thrust_macros::invariant!(|
            iter: Take<Iter<'_, i64>>,
            iter_old: Ghost<Take<Iter<'_, i64>>>,
            produced: Ghost<Seq<&Int>>,
            c: usize,
            v: FnParam<&Vec<i64>>
        |
            iter_old.0 .0 == *v.at_entry()
            && iter_old.0 .1 == 0
            && iter_old.1 == 3
            && c == produced.len());
        c += 1;
    }
    c
}

fn main() {}
