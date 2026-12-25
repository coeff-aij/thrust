//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The `ensures` of `head_same` is its `requires` by the definition of `head_is`. Were the read outside
// the length of `e` one value in the contract's text and another in the predicate, the two calls would
// give that value length 2 and length 3.

use thrust_macros::{context, ensures, ghost, predicate, requires};
use thrust_models::model::Seq;
use thrust_models::{Ghost, Model};

trait Same: Model + Sized {
    #[predicate]
    fn same(x: Self, y: Self) -> bool;
}

impl Same for [i64; 2] {
    #[predicate]
    fn same(x: Self, y: Self) -> bool {
        x == y
    }
}

impl Same for [i64; 3] {
    #[predicate]
    fn same(x: Self, y: Self) -> bool {
        x == y
    }
}

#[context]
#[predicate]
fn head_is<T: Same>(s: Seq<<T as Model>::Ty>, t: Seq<<T as Model>::Ty>) -> bool {
    T::same(t[0], s[0])
}

#[thrust::trusted]
#[context]
#[requires(T::same(t[0], s[0]))]
#[ensures(head_is::<T>(s, t))]
fn head_same<T: Same>(s: Ghost<Seq<T::Ty>>, t: Ghost<Seq<T::Ty>>, _t: T) {}

type Pairs = Seq<<[i64; 2] as Model>::Ty>;

fn main() {
    let z = 0i64;
    let e: Ghost<Pairs> = ghost!(|z: i64| -> Pairs { Seq::empty() });
    let t: Ghost<Pairs> = ghost!(|e: Ghost<Pairs>| -> Pairs { Seq::singleton(e[0]) });
    head_same(e, t, [z, z]);
    head_same(e, t, [z, z, z]);
    assert!(z == 1);
}
