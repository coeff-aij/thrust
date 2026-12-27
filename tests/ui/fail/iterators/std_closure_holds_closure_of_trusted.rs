//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Std runs `fold`, whose precondition is inferred, at a closure of its own that holds the closure
// of a trusted function, which has no contract to check the body of `fold` against.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Once;

impl Model for Once {
    type Ty = Once;
}

impl Iterator for Once {
    type Item = i64;

    fn next(&mut self) -> Option<i64> {
        None
    }

    //~v ERROR: which has no contract to check it against
    fn fold<B, F: FnMut(B, i64) -> B>(self, init: B, mut f: F) -> B {
        f(init, 1)
    }
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    let _: i64 = Once.map(|x| x).sum();
}

fn main() {
    start();
}
