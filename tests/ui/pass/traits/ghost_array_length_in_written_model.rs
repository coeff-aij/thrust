//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The model of `Counted<[i64; 2]>` is a sequence and an integer; the sequence still has the length
// of the array it is the model of.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{
    model::{Int, Seq},
    Ghost, Model,
};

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

struct Counted<T>(T, i64);

impl<T: Model> Model for Counted<T> {
    type Ty = (<T as Model>::Ty, Int);
}

#[context]
#[requires(true)]
#[ensures(T::good(s.0))]
fn content<T: Good>(s: Ghost<Counted<T>>) {}

fn main() {
    let z = 0i64;
    let g: Ghost<Counted<[i64; 2]>> =
        ghost!(|z: i64| -> Counted<[i64; 2]> { (Seq::singleton(z).concat(Seq::singleton(z)), z) });
    content::<[i64; 2]>(g);
    assert!(z == 0);
}
