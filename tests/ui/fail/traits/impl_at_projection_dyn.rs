//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A call through `dyn Tr<i64>` takes the trait's contract, and the contract of the packed `P<U>`'s `m`, an impl of
// `Tr<<B as Out>::O>`, does not meet it.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Tr<A> {
    fn m(&self) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<T: Tr<i64> + Model>(t: &T) -> i64 {
    <T as Tr<i64>>::m(t)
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
    fn m(&self) -> i64 {
        2
    }
}

fn main() {
    let p = P { b: U };
    let d: &dyn Tr<i64> = &p;
    assert!(d.m() == 1);
}
