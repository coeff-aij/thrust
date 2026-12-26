//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g` and `h` give no bound that says `U` and `V` have a model, but no other impl can apply, so the one that
// needs it is meant: the impl for every `I: A` covers neither `Option<U>` nor `&mut Option<U>`.

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

trait A {}

impl A for i64 {}

impl<I: A> A for &mut I {}

trait R {
    #[predicate]
    fn q() -> bool;
}

impl<I: A> R for I {
    #[predicate]
    fn q() -> bool {
        false
    }
}

impl<T: Model> R for Option<T> {
    #[predicate]
    fn q() -> bool {
        true
    }
}

impl<'a, T: Model> R for &'a mut Option<T> {
    #[predicate]
    fn q() -> bool {
        true
    }
}

#[requires(true)]
#[ensures(<Option<U> as R>::q() && <&'static mut Option<U> as R>::q())]
fn g<U: 'static>() {}

trait P {
    type Assoc;
}

impl P for i64 {
    type Assoc = bool;
}

impl<U: P<Assoc = V> + Model, V: Model> R for Vec<U> {
    #[predicate]
    fn q() -> bool {
        true
    }
}

#[requires(true)]
#[ensures(<Vec<U> as R>::q())]
fn h<U: P<Assoc = V>, V>() {}

fn main() {
    g::<i64>();
    h::<i64, bool>();
}
