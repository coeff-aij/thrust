//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The formulas of `g` and `keep` read `post!` of `m` at `P<U>`, an impl of `Tr<<B as Out>::O>`, as the
// trait's contract of `Tr<i64>`, which the contract of the impl's `m` does not meet.

use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

trait Tr<A> {
    fn m(x: i64) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<T: Tr<i64> + Model>(x: i64) -> i64 {
    <T as Tr<i64>>::m(x)
}

trait Out {
    type O;
}

struct U;

impl Model for U {
    type Ty = U;
}

impl Out for U {
    type O = i64;
}

struct P<B> {
    b: B,
}

impl<B: Model> Model for P<B> {
    type Ty = P<B::Ty>;
}

#[thrust_macros::context]
impl<B: Out + Model> Tr<<B as Out>::O> for P<B> {
    #[requires(true)]
    #[ensures(true)]
    fn m(x: i64) -> i64 {
        2
    }
}

#[thrust::trusted]
#[requires(post!(<T as Tr<A>>::m(0), r))]
#[ensures(post!(<T as Tr<A>>::m(0), r))]
fn keep<T: Tr<A> + Model, A: Model>(r: i64) {}

#[requires(true)]
#[ensures(post!(<T as Tr<A>>::m(x), result))]
fn g<T: Tr<A> + Model, A: Model>(x: i64) -> i64 {
    <T as Tr<A>>::m(x)
}

fn main() {
    let r = g::<P<U>, i64>(0);
    keep::<P<U>, i64>(r);
    assert!(r == 1);
}
