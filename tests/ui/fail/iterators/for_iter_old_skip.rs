//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `for` loop keeps what held on entry of its `iter_old`, which it does not change, without the
// invariant stating it (`tests/ui/pass/creusot/all_zero.rs`). Fail twin: the loop runs over
// `skip(1)`, so `iter_old` does not start at the first element and the first element is not set.
use core::iter::Skip;
use core::slice::IterMut;
use thrust_models::forall;
use thrust_models::model::{Int, Mut, Seq, UInt};
use thrust_models::Ghost;

#[thrust_macros::context]
#[thrust_macros::ensures(
    (!v).len() == (*v).len()
        && forall(|i: Int| (0 <= i && i < (!v).len()) ==> ((!v)[i] == 0))
)]
fn all_zero(v: &mut Vec<usize>) {
    for x in v.iter_mut().skip(1) {
        thrust_macros::invariant!(|iter: Skip<IterMut<'_, usize>>, produced: Ghost<Seq<Mut<UInt>>>|
            forall(|i: Int| (0 <= i && i < produced.len()) ==> (!produced[i] == 0)));
        *x = 0;
    }
}

fn main() {}
