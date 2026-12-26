//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `B: Out<O = i64>` makes the impl one of `Tr<i64>`, so the trait's contract applies to it over every `B`, and
// its `m` cannot have a contract of its own.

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
impl<B: Out<O = i64> + Model> Tr<<B as Out>::O> for P<B> {
    #[requires(true)]
    #[ensures(true)]
    fn m(x: i64) -> i64 {
        //~^ ERROR: has a contract of its own
        2
    }
}

#[requires(true)]
#[ensures(post!(<T as Tr<A>>::m(x), result))]
fn g<T: Tr<A> + Model, A: Model>(x: i64) -> i64 {
    <T as Tr<A>>::m(x)
}

fn main() {
    assert!(g::<P<U>, i64>(0) == 1);
}
