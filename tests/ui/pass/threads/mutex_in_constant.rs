//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

struct Count {
    value: Mutex<i64>,
}

const INITIAL: i64 = 1;

fn main() {
    let count = Count {
        value: Mutex::new(INITIAL),
    };
    assert!(*count.value.lock().unwrap() > 0);
}
