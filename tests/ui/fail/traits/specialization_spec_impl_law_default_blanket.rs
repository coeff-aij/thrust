//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
#![feature(specialization)]
#![allow(incomplete_features)]
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::Model;
// `specialization_spec_impl_law_default.rs` with a blanket impl, the form most of std's
// specializations take: the law `lim_nonneg` holds of the blanket impl's `lim` (`x >= 0`) but not
// of the override for `u8` (`x <= -1`), and is refuted at the blanket impl. There the self type is
// the impl's type parameter `T`, with no `T: Lim` to assume the law from: `lim` is opaque because
// the blanket impl marks it `default`, and takes no law.
trait Lim: Model {
    #[predicate]
    fn lim(x: i64) -> bool;

    #[law]
    #[requires(Self::lim(x))]
    #[ensures(x >= 0)]
    fn lim_nonneg(x: i64);
}

impl<T: Model> Lim for T {
    #[predicate]
    default fn lim(x: i64) -> bool {
        x >= 0
    }

    fn lim_nonneg(x: i64) {}
}

impl Lim for u8 {
    #[predicate]
    fn lim(x: i64) -> bool {
        x <= -1
    }
}

fn main() {}
