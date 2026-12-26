//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Arc;
use thrust_models::{forall, model::Closure};

// Dropping one owner of the closure does not end the borrow it captured.
#[thrust_macros::requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[thrust_macros::ensures(
    result == None || thrust_models::exists(|r| result == Some(r) && thrust_macros::post!(f(), r))
)]
fn call_shared<F: FnMut() -> i64>(f: F) -> Option<i64> {
    let shared = Arc::new(f);
    {
        let _other = Arc::clone(&shared);
    }
    match Arc::try_unwrap(shared) {
        Ok(mut f) => Some(f()),
        Err(_) => None,
    }
}

fn main() {
    let mut x: i64 = 0;
    let r = call_shared(|| {
        x += 1;
        x
    });
    if let Some(_) = r {
        assert!(x == 0);
    }
}
