//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::exists;

#[derive(PartialEq)]
enum E {
    A,
    B(i64),
    C(Option<i64>),
}

impl thrust_models::Model for E {
    type Ty = Self;
}

#[requires(x == E::B(3))]
#[ensures(true)]
fn test_b(x: E) {
    if let E::B(n) = x {
        assert!(n == 4);
    } else {
        loop {}
    }
}

#[requires(exists(|k: i64| x == E::C(Some(k))))]
#[ensures(true)]
fn test_c(x: E) {
    if let E::C(Some(k)) = x {
        let _ = k;
    } else {
        loop {}
    }
}

fn main() {
    test_b(E::B(3));
    test_c(E::C(Some(7)));
}
