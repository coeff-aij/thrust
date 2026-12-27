//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The elements of a model `Array` in a ghost value have the facts of their type.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{
    model::{Array, Int},
    Ghost, Model,
};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for usize {
    #[predicate]
    fn good(x: Self) -> bool {
        x >= 0
    }

    fn all_good(x: Self) {}
}

type Counts = Array<Int, <usize as Model>::Ty>;

#[context]
#[requires(true)]
#[ensures(T::good(a[0]))]
fn first<T: Good>(a: Ghost<Array<Int, T::Ty>>, _t: T) {}

#[requires(z >= 1)]
#[ensures(true)]
fn below(a: Ghost<Counts>, z: usize) {
    let b: Ghost<Counts> =
        ghost!(|a: Ghost<Counts>, z: usize| -> Array<Int, <usize as Model>::Ty> {
            a.store(0, z - 1)
        });
    first::<usize>(b, z);
}

fn main() {}
