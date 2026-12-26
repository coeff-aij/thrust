//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of the pass test, with a wrong value of the crate type's default.

use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

struct One {
    n: i64,
}

impl Model for One {
    type Ty = One;
}

impl Default for One {
    #[requires(true)]
    #[ensures(result.n == 1)]
    fn default() -> One {
        One { n: 1 }
    }
}

#[requires(true)]
#[ensures(post!(<T as Default>::default(), result))]
fn make<T: Default + Model>() -> T {
    T::default()
}

fn main() {
    let one: One = make();
    assert!(one.n == 2);
}
