//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    {
        let mut guards = Vec::new(); //~ ERROR: whose release Thrust would not see
        guards.push(count.lock().unwrap());
        *guards[0] = -1;
    }
    assert!(*count.lock().unwrap() > 0);
}
