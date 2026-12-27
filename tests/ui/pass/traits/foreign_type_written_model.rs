//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A crate writes the model of a type of another crate as that of an array: a value of it is one where
// its contract says that it has the length of the array.

use std::iter::Empty;

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{model::Seq, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    fn all_good(x: Self) {}
}

impl<T: Model> Model for Empty<T> {
    type Ty = <T as Model>::Ty;
}

#[context]
#[requires(true)]
#[ensures(T::good(x))]
fn is_good<T: Good>(x: Empty<T>) {}

#[thrust::trusted]
#[requires(true)]
#[ensures(result.len() == 2)]
fn made() -> Empty<[i64; 2]> {
    std::iter::empty()
}

fn main() {
    let z = 0i64;
    is_good::<[i64; 2]>(made());
    assert!(z == 0);
}
