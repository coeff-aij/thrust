//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `post!` of a method names the contract of the impl that a call runs: that of the impl for types with a
// model only where a bound gives one.

#![allow(unused_variables)]

use thrust_macros::{context, ensures, post, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

struct NoModel(i64);

trait R<T> {
    fn m(x: i64) -> i64;
}

#[context]
impl<T: Model> R<T> for S {
    #[requires(true)]
    #[ensures(result == 2)]
    fn m(x: i64) -> i64 {
        2
    }
}

impl R<NoModel> for S {
    #[requires(true)]
    #[ensures(result == 1)]
    fn m(x: i64) -> i64 {
        1
    }
}

#[requires(post!(<S as R<U>>::m(x), r))]
#[ensures(r == 2)]
fn g<U>(x: i64, r: i64) {}

fn main() {
    let y = <S as R<NoModel>>::m(0);
    g::<NoModel>(0, y);
    assert!(y == 2);
}
