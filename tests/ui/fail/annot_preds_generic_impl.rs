//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

use thrust_macros::{ensures, predicate, requires};
struct Holder<T> {
    value: T,
}

impl<T> Holder<T> {
    #[predicate]
    fn positive(value: T, x: i64) -> bool {
        Self::nonnegative(value, x) && x != 0
    }

    #[predicate]
    fn nonnegative(value: T, x: i64) -> bool {
        x >= 0
    }
}

#[requires(Holder::<i64>::positive(x, x))]
#[ensures(result > 1)]
fn positive_int(x: i64) -> i64 {
    x
}

#[requires(Holder::<bool>::positive(flag, x))]
#[ensures(result > 1)]
fn positive_bool(flag: bool, x: i64) -> i64 {
    x
}

fn main() {
    assert!(positive_int(1) > 0);
    assert!(positive_bool(true, 1) > 0);
}
