//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A caller violates the requires of a trait impl method, which names an enum variant by a path
// that starts with `self::`: the `self` there is the module, not the receiver.
use thrust_models::Model;
trait Base {}
trait Tr {
    fn m(&self, e: E) -> i32;
}
#[derive(PartialEq)]
enum E {
    A(i64),
    B(bool),
}
impl Model for E {
    type Ty = E;
}
struct S;
impl Model for S {
    type Ty = ();
}
impl Base for S {}

impl<T: Base + Model> Tr for T {
    #[thrust::trusted]
    #[thrust_macros::requires(e == self::E::A(1))]
    #[thrust_macros::ensures(true)]
    fn m(&self, e: E) -> i32 {
        0
    }
}

fn main() {
    let _ = S.m(E::B(true));
}
