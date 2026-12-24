//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// An `exists` over a constructor's payload in a generic contract, read at an instance: the
// selector the payload is stated by takes the instance's sorts.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
use thrust_models::exists;

#[requires(exists(|v: <T as Model>::Ty| x == Some(v)))]
#[ensures(Some(result) == x)]
fn known<T: Model + Copy>(x: Option<T>) -> T {
    x.unwrap()
}

fn main() {
    let v = known(None::<i64>);
    assert!(v == 3);
}
