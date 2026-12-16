//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A block in a method of a generic impl names `Self` and the receiver in the macros of its body:
// a lemma of the impl applied by `use_lemma!(Self::..)`, and a `proof_assert!` whose closure takes
// `self`. `below` is opaque, and the lemma gives it of `n`, not of `n - 1`.
use thrust_macros::{ensures, lemma, predicate, requires};
use thrust_models::Model;
#[derive(Clone, Copy)]
pub struct Calc<C> {
    c: C,
}
impl<C: Model> Model for Calc<C> {
    type Ty = <C as Model>::Ty;
}
#[thrust_macros::context]
impl<C: Copy + Model<Ty: PartialEq>> Calc<C> {
    #[predicate]
    #[thrust::opaque]
    fn below(calc: Calc<C>, n: i64) -> bool {
        0 <= n
    }
    #[thrust::reveal]
    #[lemma]
    #[requires(0 <= n)]
    #[ensures(Self::below(calc, n))]
    fn below_of_nonneg(calc: Calc<C>, n: i64) {}

    #[requires(0 <= n)]
    #[ensures(0 <= result)]
    fn step(&self, n: i64) -> i64 {
        let m = thrust_macros::block_contract!(
            |self: &Self, n: i64| -> i64
            requires(0 <= n),
            ensures(Self::below(*self, result) && result == n),
            {
                thrust_macros::use_lemma!(Self::below_of_nonneg(*self, n));
                thrust_macros::proof_assert!(|self: &Calc<C>, n: i64| Self::below(*self, n - 1));
                n
            }
        );
        m
    }
}
fn main() {}
