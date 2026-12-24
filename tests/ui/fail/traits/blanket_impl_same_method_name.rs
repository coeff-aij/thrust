//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A call of one of several blanket impls' methods gets that impl's contract, not another's.
use thrust_models::Model;
trait Base {}
struct S;
impl Model for S {
    type Ty = ();
}
impl Base for S {}

mod a {
    pub trait Tr {
        fn m(&self) -> i32;
    }
}
mod b {
    pub trait Tr {
        fn m(&self) -> i32;
    }
}
trait Gen<X> {
    fn m(&self) -> i32;
}

impl<T: Base + Model> a::Tr for T {
    #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 1)]
    fn m(&self) -> i32 {
        1
    }
}
impl<T: Base + Model> b::Tr for T {
    #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 2)]
    fn m(&self) -> i32 {
        2
    }
}
impl<T: Base + Model> Gen<i32> for T {
    #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 3)]
    fn m(&self) -> i32 {
        3
    }
}
impl<T: Base + Model> Gen<u32> for T {
    #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 4)]
    fn m(&self) -> i32 {
        4
    }
}

fn main() {
    assert!(<S as Gen<u32>>::m(&S) == 3);
}
