//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The call in `one` takes the trait's contract of `Tr<i64>`, which accepts any argument. The contract of the
// impl's `m`, over every `B`, accepts only positive ones.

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
    #[requires(x > 0)]
    #[ensures(result == 1)]
    fn m(x: i64) -> i64 {
        assert!(x > 0);
        1
    }
}

#[requires(true)]
#[ensures(result == 1)]
fn one<T: Tr<i64> + Model>(x: i64) -> i64 {
    <T as Tr<i64>>::m(x)
}

fn main() {
    one::<P<U>>(0);
}
