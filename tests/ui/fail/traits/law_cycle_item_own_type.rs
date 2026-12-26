//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A limit of the check for laws proved by themselves: laws come with `Node`, through `Value`, and the
// child of `X` is `X`. `pass/traits/law_cycle_item_bound.rs` has the way out, `Child` in a trait of its
// own.

use thrust_macros::{ensures, law, predicate};

trait L {
    #[predicate]
    fn r() -> bool;

    #[law]
    #[ensures(Self::r())]
    fn holds() {}
}

trait Node {
    type Child: Node;
    type Value: L;
}

impl L for i64 {
    #[predicate]
    fn r() -> bool {
        true
    }
}

struct X;

impl Node for X { //~ ERROR: a law may be proved by itself
    type Child = X;
    type Value = i64;
}

fn main() {}
