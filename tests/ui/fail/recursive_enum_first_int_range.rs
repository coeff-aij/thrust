//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/recursive_enum_first_int_range.rs`: 255 is a `u8`.

use thrust_macros::proof_assert;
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

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn first(l: List<'static, u8>) {
    proof_assert!(|l: List<'static, u8>| match l {
        List::Cons(x, _) => x <= 254,
        List::Nil => true,
    });
}

fn main() {}
