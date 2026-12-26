//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

struct Count {
    value: Mutex<i64>,
}

const COUNT: Count = Count {
    value: Mutex::new(1),
};

fn main() { //~ ERROR: in a constant or a static is not supported
    let count = COUNT;
    assert!(*count.value.lock().unwrap() > 0);
}
