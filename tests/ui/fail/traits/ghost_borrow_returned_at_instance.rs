//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A function over `T` returns the borrow it takes, and the caller writes through it a ghost that is no
// `[i64; 2]`: the final value of the borrow is not one that the function leaves.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{model::Seq, Ghost, Model};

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

#[requires(true)]
#[ensures(result == g)]
fn convert<T: Model, V: Model<Ty = <T as Model>::Ty>>(g: Ghost<T>) -> Ghost<V> {
    ghost!(|g: Ghost<T>| -> V { g })
}

#[context]
#[requires(true)]
#[ensures(*result == *x && !result == !x && T::good(!x))]
fn same<T: Good>(x: &mut Ghost<T>) -> &mut Ghost<T> {
    x
}

fn main() {
    let z = 0i64;
    let a = [0i64, 0];
    let v: Ghost<Vec<i64>> = ghost!(|| -> Vec<i64> { Seq::empty() });
    let mut g: Ghost<[i64; 2]> = ghost!(|a: [i64; 2]| -> [i64; 2] { a });
    *same::<[i64; 2]>(&mut g) = convert::<Vec<i64>, [i64; 2]>(v);
    assert!(z == 1);
}
