//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The body of a blanket impl's method is checked against its contract, and a caller uses it.
use thrust_models::Model;
trait Base {}
trait Tr {
    fn m(&self, x: i32) -> i32;
}
struct S;
impl Model for S {
    type Ty = ();
}
impl Base for S {}

impl<T: Base + Model> Tr for T {
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(result == x + 1)]
    fn m(&self, x: i32) -> i32 {
        x + 1
    }
}

fn main() {
    let r = S.m(1);
    assert!(r == 2);
}
