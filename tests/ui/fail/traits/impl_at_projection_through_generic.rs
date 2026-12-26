//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `one` calls `m` at `T`, `two` uses it at `P<B>` for any `B` whose `O` is `i64`, and `main` at `P<U>`, where the
// contract of the impl's `m`, over every `B`, does not meet the trait's.

use thrust_macros::{ensures, requires};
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

#[requires(true)]
#[ensures(result == 1)]
fn one<T: Tr<i64> + Model>(x: i64) -> i64 {
    <T as Tr<i64>>::m(x)
}

#[requires(true)]
#[ensures(result == 1)]
fn two<B: Out<O = i64> + Model>(x: i64) -> i64 {
    one::<P<B>>(x)
}

fn main() {
    assert!(two::<U>(0) == 1);
}
