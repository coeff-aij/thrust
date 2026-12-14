//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `for` over std's `Skip`: `skip(1)` drops the first item of a non-empty vector.
// Fail twin: it drops only one.
use core::iter::Skip;
use core::slice::Iter;
use thrust_macros::{ensures, requires};
use thrust_models::FnParam;
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(true)]
#[ensures(v.len() == 0 || result + 1 < v.len())]
fn count_after_first(v: &Vec<i64>) -> usize {
    let mut c = 0;
    for _x in v.iter().skip(1) {
        thrust_macros::invariant!(|
            iter: Skip<Iter<'_, i64>>,
            iter_old: Ghost<Skip<Iter<'_, i64>>>,
            produced: Ghost<Seq<&Int>>,
            c: usize,
            v: FnParam<&Vec<i64>>
        |
            iter_old.0 .0 == *v.at_entry()
            && iter_old.0 .1 == 0
            && iter_old.1 == 1
            && c == produced.len());
        c += 1;
    }
    c
}

fn main() {}
