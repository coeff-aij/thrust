//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract covers `Tr<(i64, bool)>` only, which `P<U>` implements as `Tr<(<B as Out>::O, bool)>`. The
// contract of the impl's `m`, over every `B`, does not meet it.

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
fn _extern_spec_m<T: Tr<(i64, bool)> + Model>(x: i64) -> i64 {
    <T as Tr<(i64, bool)>>::m(x)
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
impl<B: Out + Model> Tr<(<B as Out>::O, bool)> for P<B> {
    #[requires(true)]
    #[ensures(true)]
    fn m(x: i64) -> i64 {
        2
    }
}

#[requires(true)]
#[ensures(post!(<T as Tr<A>>::m(x), result))]
fn g<T: Tr<A> + Model, A: Model>(x: i64) -> i64 {
    <T as Tr<A>>::m(x)
}

fn main() {
    assert!(g::<P<U>, (i64, bool)>(0) == 1);
}
