//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof of a law at a list rests on the range of the first integer, which every list has, and the
// law holds of a list that the program has.

use thrust_macros::{context, ensures, law, predicate, proof_assert, requires};
use thrust_models::Model;

#[derive(Clone, Copy)]
enum List<'a, T> {
    Nil,
    Cons(T, &'a List<'a, T>),
}

impl<'a, T: Model> Model for List<'a, T>
where
    T::Ty: 'a,
{
    type Ty = List<'a, T::Ty>;
}

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for List<'static, u8> {
    #[predicate]
    fn good(x: Self) -> bool {
        match x {
            List::Cons(n, _) => n <= 255,
            List::Nil => true,
        }
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(T::good(t))]
fn is_good<T: Good>(t: T) {}

#[requires(true)]
#[ensures(true)]
fn first(l: List<'static, u8>) {
    is_good(l);
    proof_assert!(|l: List<'static, u8>| match l {
        List::Cons(n, _) => n <= 255,
        List::Nil => true,
    });
}

fn main() {}
