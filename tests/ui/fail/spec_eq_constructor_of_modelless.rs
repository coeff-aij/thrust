//@compile-flags: -A unused -C debug-assertions=off

// A constructor that holds a value without a model is compared with nothing: `e == Some(f)` would hold of any two
// strings.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

enum E<T> {
    Empty,
    Holds(T),
}

impl<T> Model for E<T> {
    type Ty = E<T>;
}

#[thrust::trusted]
#[requires(e == Some(f))] //~ ERROR: cannot compare values of `std::option::Option<E<&str>>`
#[ensures(true)]
fn same<T>(e: Option<E<T>>, f: E<T>) {}

fn main() {
    same(Some(E::Holds("a")), E::Holds("b"));
}
