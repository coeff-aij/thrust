//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/generic_seq_read_outside_length.rs`: were `e[0]` one value at both calls,
// it would have length 2 and length 3, a contradiction.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::{Ghost, Model};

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

impl Good for [i64; 3] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 3
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(T::good(s[0]))]
fn first<T: Good>(s: Ghost<Seq<T::Ty>>, _t: T) {}

fn main() {
    let z = 0i64;
    let e: Ghost<Seq<Seq<Int>>> = ghost!(|z: i64| -> Seq<Seq<Int>> { Seq::empty() });
    first(e, [z, z]);
    first(e, [z, z, z]);
    assert!(z == 1);
}
