//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// std.rs's spec of `Default::default` leaves its postcondition to the impls. The call in `make` gives
// what `post!` names there, so a caller learns the contract of the type it makes: the crate's, std.rs's
// for `Option` and `i64`, and nothing for `bool`, which has none.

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
    assert!(one.n == 1);
    let none: Option<i64> = make();
    assert!(none.is_none());
    let int: i64 = make();
    assert!(int == 0);
    let flag: bool = make();
}
