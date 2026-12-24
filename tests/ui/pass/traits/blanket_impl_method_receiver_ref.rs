//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A blanket impl's method that takes its receiver by reference and returns references, with the lifetimes elided or named.
use thrust_models::Model;
trait Base {}
trait Tr {
    fn pick<'a>(&'a self, other: &'a i32) -> &'a i32;
    fn me(&self) -> &Self;
}
struct S;
impl Model for S {
    type Ty = ();
}
impl Base for S {}
impl<T: Base + Model> Tr for T {
    #[thrust_macros::requires(*other >= 0)]
    #[thrust_macros::ensures(*result == *other)]
    fn pick<'a>(&'a self, other: &'a i32) -> &'a i32 {
        other
    }

    #[thrust_macros::ensures(true)]
    fn me(&self) -> &Self {
        self
    }
}

fn main() {
    let v = 5;
    let r = S.pick(&v);
    assert!(*r == 5);
    let _ = S.me();
}
