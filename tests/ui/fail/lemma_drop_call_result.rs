//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A value a lemma gets from a call is not its own borrow: its drop does not resolve it.
use thrust_models::model::{Int, Mut};
use thrust_models::Model;

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == x)]
fn same<T: Model>(x: T) -> T
where
    T::Ty: PartialEq,
{
    x
}

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*x == !x)]
fn resolved(x: Mut<Int>) {
    let y = same(x);
}

fn main() {}
