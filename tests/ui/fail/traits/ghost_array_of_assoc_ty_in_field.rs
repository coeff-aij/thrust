//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/ghost_array_of_assoc_ty_in_field.rs`: the array is empty.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{model::{Int, Seq}, Ghost, Model};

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

trait Has {
    type Elem: Good;
}

struct Pairs;

impl Model for Pairs {
    type Ty = Pairs;
}

impl Has for Pairs {
    type Elem = [i64; 2];
}

struct Item<H: Has>(H::Elem, i64);

impl<H: Has> Model for Item<H> {
    type Ty = (<H::Elem as Model>::Ty, Int);
}

#[context]
#[requires(true)]
#[ensures(<H::Elem as Good>::good(s.0))]
fn all<H: Has>(s: Ghost<Item<H>>) {}

fn main() {
    let z = 0i64;
    let g: Ghost<Item<Pairs>> = ghost!(|z: i64| -> Item<Pairs> { (Seq::empty(), z) });
    all::<Pairs>(g);
    assert!(z == 0);
}
