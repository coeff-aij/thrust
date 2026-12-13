//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
// RQ2 extension, generic form of Creusot's loop `all_zero` (`examples/iterators/03_std_iterators.rs`,
// 3620de437), derived from it (not Creusot's code). `zero_all` loops over any `IteratorSpec` whose
// items are `&mut usize` and writes 0 through each; its contract says the final value of every
// produced item is 0 (Creusot's invariant `forall i. ^produced[i] == 0`, as a postcondition over
// `produces`). `all_zero` calls it at `slice::IterMut` and proves Creusot's property, the vector
// keeps its length and ends all zero, from std.rs's `IteratorSpec` of `IterMut` alone.
// Fail twin: the loop writes 1.
use thrust_models::model::{Int, Mut, Seq, UInt};
use thrust_models::{exists, forall, FnParam, Ghost, Model};

#[thrust_macros::requires(I::inv(it))]
#[thrust_macros::ensures(exists(|
    prod: Seq<Mut<UInt>>,
    done: <I as Model>::Ty,
    fin: <I as Model>::Ty
|
    I::produces(it, prod, done)
    && I::completed(Mut::new(done, fin))
    && forall(|i: Int| 0 <= i && i < prod.len() ==> !prod[i] == 0)))]
pub fn zero_all<'a, I: IteratorSpec<Item = &'a mut usize>>(it: I) {
    for x in it {
        thrust_macros::invariant!(|
            iter: I,
            iter_old: Ghost<I>,
            produced: Ghost<Seq<Mut<UInt>>>,
            it: FnParam<I>
        |
            iter_old == it.at_entry()
            && forall(|i: Int| 0 <= i && i < produced.len() ==> !produced[i] == 0));
        *x = 1;
    }
}

#[thrust_macros::context]
#[thrust_macros::ensures(
    (!v).len() == (*v).len() && forall(|i: Int| 0 <= i && i < (*v).len() ==> (!v)[i] == 0)
)]
pub fn all_zero(v: &mut Vec<usize>) {
    zero_all(v.iter_mut())
}
