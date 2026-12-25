//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A contract that nothing checks may quantify over a type parameter that stands for a type without
// values.
use std::convert::Infallible;
use thrust_models::{forall, Model};

trait Holds: Model + Sized {
    #[thrust_macros::predicate]
    fn holds(x: Self) -> bool;
}

impl Holds for Infallible {
    #[thrust_macros::predicate]
    fn holds(x: Self) -> bool {
        false
    }
}

#[thrust::trusted]
#[thrust_macros::ensures(forall(|x: T::Ty| T::holds(x)))]
fn all<T: Holds>() {}

#[thrust::trusted]
#[thrust_macros::ensures(forall(|o: Option<T::Ty>| match o { Some(x) => T::holds(x), None => true }))]
fn all_options<T: Holds>() {}

fn main() {
    let x = 0i64;
    all::<Infallible>();
    all_options::<Infallible>();
    assert!(x == 0);
}
