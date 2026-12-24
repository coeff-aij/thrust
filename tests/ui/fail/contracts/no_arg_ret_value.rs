//@error-in-other-file: Unsat

use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(result == 5)]
fn five() -> i64 {
    4
}

fn main() {
    assert!(five() == 5);
}
