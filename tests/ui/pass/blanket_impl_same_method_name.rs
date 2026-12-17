//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Blanket impls of different traits, and of one trait at different arguments, with the same method
// name each carry their own contract.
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
    assert!(a::Tr::m(&S) == 1);
    assert!(b::Tr::m(&S) == 2);
    assert!(<S as Gen<i32>>::m(&S) == 3);
    assert!(<S as Gen<u32>>::m(&S) == 4);
}
