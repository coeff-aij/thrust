//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trusted `ensures` binds a variable at a type that names no type parameter, which ranges over every
// payload, and is false. The `requires` asks the same of the values that `T` stands for: were these the
// values of `Option<usize>` only, the call would be accepted and give a contradiction.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{forall, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;
}

impl Good for Option<usize> {
    #[predicate]
    fn good(x: Self) -> bool {
        match x {
            Some(n) => n >= 0,
            None => true,
        }
    }
}

#[context]
#[predicate]
fn every_good<T: Good>(_y: T) -> bool {
    forall(|x: <T as Model>::Ty| T::good(x))
}

#[thrust::trusted]
#[requires(every_good::<Option<usize>>(o))]
#[ensures(forall(|x: Option<usize>| match x { Some(n) => n >= 0, None => true }))]
fn every_option(o: Option<usize>) {}

fn main() {
    let z = 0i64;
    every_option(Some(3usize));
    assert!(z == 1);
}
