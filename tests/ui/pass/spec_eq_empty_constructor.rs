//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `str` has no model, so a specification cannot compare two `Option<&str>`. Comparing one with `None` compares
// constructors only, and says which one it is.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

enum E<T> {
    Empty,
    Holds(T),
}

impl<T> Model for E<T> {
    type Ty = E<T>;
}

#[requires(e == E::Empty)]
#[ensures(true)]
fn only_empty<T>(e: E<T>) {
    assert!(matches!(e, E::Empty));
}

#[requires(true)]
#[ensures(result != E::Empty)]
fn holds<T>(value: T) -> E<T> {
    E::Holds(value)
}

fn main() {
    let text = Some("a");
    assert!(text.is_some());
    assert!(!text.is_none());
    let none: Option<&str> = None;
    assert!(none.is_none());
    only_empty::<&str>(E::Empty);
    assert!(matches!(holds("a"), E::Holds(_)));
}
