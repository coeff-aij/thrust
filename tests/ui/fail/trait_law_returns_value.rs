//@compile-flags: -C debug-assertions=off

// A law states a property of its arguments and returns `()`: its `result` would be the value the
// implementation's body returns, which the law cannot name.
use thrust_macros::{ensures, law};
trait P {
    #[thrust_macros::predicate]
    fn p(self) -> bool;

    #[law]
    #[ensures(result)]
    fn l(a: &Self) -> bool; //~ ERROR: returns `bool`
}

fn main() {}
