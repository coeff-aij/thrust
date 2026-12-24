//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

use spec::positive;
use thrust_macros::{ensures, requires};
mod spec {
    use thrust_macros::predicate;
    #[predicate]
    pub fn positive(x: i64) -> bool {
        x > 0
    }
}

#[requires(positive(x))]
#[ensures(result > 0)]
fn id(x: i64) -> i64 {
    x
}

fn main() {
    assert!(id(0) >= 0);
}
