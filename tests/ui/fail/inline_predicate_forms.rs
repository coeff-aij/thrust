//@compile-flags: -Adead_code -C debug-assertions=off

// An inline predicate is expanded at its calls, so it needs a body written in Rust and is never
// opaque.
use thrust_macros::predicate;

trait Bounded {
    #[predicate(inline)]
    fn bounded(self) -> bool; //~ ERROR: an inline predicate needs a body
}

#[predicate(inline)]
fn raw(x: i64) -> bool { //~ ERROR: an inline predicate's body is a Rust expression, not SMT-LIB2
    "(> x 0)";
    true
}

#[predicate(inline)]
#[thrust::opaque]
fn hidden(x: i64) -> bool { //~ ERROR: an inline predicate cannot be `#[thrust::opaque]`
    x > 0
}

fn main() {}
