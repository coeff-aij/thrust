//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Creusot's `all_zero` (`examples/iterators/03_std_iterators.rs`, 3620de437): every element of the
// vector is set to zero by a `for` loop over `iter_mut`. `slice::IterMut` implements
// `IteratorSpec` in std.rs, so the loop has the history `produced` of the `&mut usize` it handed
// out, and the invariant is Creusot's `forall<i> 0 <= i && i < produced.len() ==> (^produced[i])@ == 0`.
// Creusot's loop keeps the iterator it started from, `iter_old`, as a snapshot, and what held of it
// before the loop; Thrust keeps it too, as the loop does not change `iter_old`. With no invariant
// written, Thrust infers one.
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
    for x in v.iter_mut() {
        thrust_macros::invariant!(|iter: IterMut<'_, usize>, produced: Ghost<Seq<Mut<UInt>>>|
            forall(|i: Int| (0 <= i && i < produced.len()) ==> (!produced[i] == 0)));
        *x = 0;
    }
}
