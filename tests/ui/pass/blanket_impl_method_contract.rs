//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A method of a blanket impl has a contract of its own: the impl has no nominal self type for the
// wrapper that carries it, so it is a free function.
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
    #[thrust::trusted]
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(true)]
    fn m(&self, x: i32) -> i32 {
        x
    }
}

fn main() {
    let _ = S.m(1);
}
