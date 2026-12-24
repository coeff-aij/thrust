//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::model::{Int, Seq};

#[requires(true)]
#[ensures(
    // wrong: empty.concat(singleton(x)) is singleton(x), not empty
    Seq::<Int>::empty().concat(Seq::singleton(x)) == Seq::<Int>::empty()
)]
fn concat_eq_singleton(x: Int) -> () {
    let _ = x;
}

fn main() {}
