//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unreachable-patterns
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/formula_match_omitted_variant_value.rs`: a Boolean `match` around the
// formula reads the payload only where the pattern matches.
use std::convert::Infallible;
use thrust_macros::{context, ensures, law, predicate, requires};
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

enum E<X> {
    A((X, X)),
    B(Infallible),
}

impl<X> Model for E<X> {
    type Ty = Self;
}

#[context]
#[requires(matches!(r, E::A(_)))]
#[ensures(match r { E::A(p) => T::good(p.0) })]
fn first<T: Good>(r: Ghost<E<T::Ty>>, _t: T) {}

fn main() {}
