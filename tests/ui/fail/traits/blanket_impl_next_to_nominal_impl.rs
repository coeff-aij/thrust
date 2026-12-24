//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The blanket impl's contract does not apply to a nominal impl of the same trait.
use thrust_models::Model;
trait Base {}
trait Tr {
    fn m(&self) -> i32;
}
struct S;
impl Model for S {
    type Ty = ();
}
impl Base for S {}

impl<T: Base + Model> Tr for T {
    #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 1)]
    fn m(&self) -> i32 {
        1
    }
}

struct W;
impl Model for W {
    type Ty = ();
}

impl Tr for W {
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 2)]
    fn m(&self) -> i32 {
        2
    }
}

fn main() {
    assert!(W.m() == 1);
}
