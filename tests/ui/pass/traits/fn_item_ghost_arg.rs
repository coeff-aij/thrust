//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/fn_item_ghost_arg.rs`: the element is an `[i64; 2]`.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::{Ghost, Model};

trait Lawful: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Lawful for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(T::good(s[0]))]
fn first_is_good<T: Lawful>(s: Ghost<Seq<T::Ty>>, _t: T) {}

fn apply<A, B, F: Fn(A, B)>(f: F, a: A, b: B) {
    f(a, b)
}

fn main() {
    let z = 0i64;
    let s: Ghost<Seq<Seq<Int>>> = ghost!(|z: i64| -> Seq<Seq<Int>> {
        Seq::singleton(Seq::singleton(z).push(z))
    });
    apply(first_is_good::<[i64; 2]>, s, [z, z]);
    assert!(z == 0);
}
