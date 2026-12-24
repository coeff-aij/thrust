//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A caller violates the `requires` of a method of an impl whose trait path names `Self`.
use std::ops::Add;
use thrust_models::Model;
struct Foo(i32);
impl Model for Foo {
    type Ty = (i32,);
}
impl Add<Self> for Foo {
    type Output = Foo;
    #[thrust_macros::requires(r.0 > 0)]
    #[thrust_macros::ensures(true)]
    fn add(self, r: Self) -> Foo {
        Foo(r.0)
    }
}

fn main() {
    let _ = Foo(1) + Foo(0);
}
