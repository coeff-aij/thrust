//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The payload of a list has the facts of its type, the code points of a `char`, though the list recurs.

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
fn first(l: List<'static, char>) {
    proof_assert!(|l: List<'static, char>| match l {
        List::Cons(x, _) => x <= '\u{10FFFF}',
        List::Nil => true,
    });
}

fn main() {}
