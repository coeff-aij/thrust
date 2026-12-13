//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
// RQ2 extension, generic form of Creusot's loops `slice_iter`, `vec_iter` and
// `sum_range` (`examples/iterators/03_std_iterators.rs`, 3620de437). The generic function
// `count_items` is derived from those loops (it is not Creusot's code): the loop counts the items
// of any `IteratorSpec` iterator, and its contract says the count is the length of the produced
// sequence. Each concrete loop is a call at one instance; its property is implied by the
// instance's `IteratorSpec` through `count_items`'s contract alone. Each client keeps Creusot's
// preconditions and postcondition; `count_items` itself needs no length bound. `enumerate_range`
// is not here: its property is about the pairs, not the count. `sum_range` returns the count as a
// `usize` where Creusot returns `isize` (`as isize` makes the goal time out at 60 s); the property
// `result == n` is over the same mathematical integers (tests/ui/pass/creusot/README.md).
// Fail twin: `sum_range` claims `result == n + 1`.
use thrust_models::model::{Mut, Seq};
use thrust_models::{exists, FnParam, Ghost, Model};

#[thrust_macros::requires(I::inv(it))]
#[thrust_macros::ensures(exists(|
    prod: Seq<<I::Item as Model>::Ty>,
    done: <I as Model>::Ty,
    fin: <I as Model>::Ty
|
    I::produces(it, prod, done) && I::completed(Mut::new(done, fin)) && result == prod.len()))]
pub fn count_items<I: IteratorSpec>(it: I) -> usize
where
    I::Item: Model,
{
    let mut i = 0;
    for _ in it {
        thrust_macros::invariant!(|
            iter: I,
            iter_old: Ghost<I>,
            produced: Ghost<Seq<<I::Item as Model>::Ty>>,
            i: usize,
            it: FnParam<I>
        |
            iter_old == it.at_entry() && i == produced.len());
        i += 1;
    }
    i
}

#[thrust_macros::context]
#[thrust_macros::requires(slice.len() < 1000)]
#[thrust_macros::ensures(result == slice.len())]
pub fn slice_iter<T: Model>(slice: &[T]) -> usize {
    count_items(slice.iter())
}

#[thrust_macros::context]
#[thrust_macros::requires(vec.len() < 1000)]
#[thrust_macros::ensures(result == vec.len())]
pub fn vec_iter<T: Model>(vec: &Vec<T>) -> usize {
    count_items(vec.into_iter())
}

#[thrust_macros::context]
#[thrust_macros::requires(n >= 0)]
#[thrust_macros::ensures(result == n + 1)]
pub fn sum_range(n: isize) -> usize {
    count_items(0..n)
}

