//@compile-flags: -C debug-assertions=off

// The length of the array is the caller's: nothing can check it here, and a caller at `N = 2` would
// rely on it.

use thrust_models::{model::Seq, Ghost};

fn empty<const N: usize>() -> Ghost<[i64; N]> {
    thrust_macros::ghost!(|| -> [i64; N] { Seq::empty() })
    //~^ ERROR: the value made here holds an array of length `N`, which is not known here
}

fn main() {
    empty::<2>();
}
