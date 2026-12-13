//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
// RQ2 extension, generic form of Creusot's `inc_max_repeat` (`tests/should_succeed/rusthorn/inc_max_repeat.rs`,
// 3620de437), derived from it (not Creusot's code). `inc_max_repeat_loop` runs Creusot's loop body
// (`take_max`, then increment the larger) once per item of any `IteratorSpec` iterator and
// returns `a` and `b`; its contract says that, with `k` the number of items produced, one of them
// is at least the other plus `k` (Creusot's second invariant). `inc_max_repeat` calls it at
// `Range<u32>` (`0..n`) with Creusot's precondition and asserts Creusot's final assertion. Creusot's
// first invariant (`a <= 1_000_000 + produced.len()`) is its overflow bound and is not stated:
// the contract is over mathematical integers (see tests/ui/pass/creusot/README.md), so overflow
// freedom is not proved here.
// Fail twin: the client asserts `a >= b + n + 1 || b >= a + n + 1`.
use thrust_models::model::{Mut, Seq};
use thrust_models::{exists, FnParam, Ghost, Model};

#[thrust_macros::context]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    *ma >= *mb && *mb == !mb && ma == result || *ma < *mb && *ma == !ma && mb == result
)]
fn take_max<'a>(ma: &'a mut u32, mb: &'a mut u32) -> &'a mut u32 {
    if *ma >= *mb { ma } else { mb }
}

#[thrust_macros::requires(I::inv(it))]
#[thrust_macros::ensures(exists(|
    prod: Seq<<I::Item as Model>::Ty>,
    done: <I as Model>::Ty,
    fin: <I as Model>::Ty
|
    I::produces(it, prod, done)
    && I::completed(Mut::new(done, fin))
    && (result.0 >= result.1 + prod.len() || result.1 >= result.0 + prod.len())))]
pub fn inc_max_repeat_loop<I: IteratorSpec>(mut a: u32, mut b: u32, it: I) -> (u32, u32)
where
    I::Item: Model,
{
    for _ in it {
        thrust_macros::invariant!(|
            iter: I,
            iter_old: Ghost<I>,
            produced: Ghost<Seq<<I::Item as Model>::Ty>>,
            a: u32,
            b: u32,
            it: FnParam<I>
        |
            iter_old == it.at_entry() && (a >= b + produced.len() || b >= a + produced.len()));
        let mc = take_max(&mut a, &mut b);
        *mc += 1;
    }
    (a, b)
}

#[thrust_macros::context]
#[thrust_macros::requires(a <= 1_000_000 && b <= 1_000_000 && n <= 1_000_000)]
pub fn inc_max_repeat(a: u32, b: u32, n: u32) {
    let (a, b) = inc_max_repeat_loop(a, b, 0..n);
    assert!(a >= b + n + 1 || b >= a + n + 1);
}
