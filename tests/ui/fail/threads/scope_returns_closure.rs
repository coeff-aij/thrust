//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

// The closure a thread returns still writes through the borrow it captured.
fn main() {
    let mut x: i64 = 0;
    let r = &mut x;
    {
        let mut add = thread::scope(|s| {
            s.spawn(move || {
                move || {
                    *r += 1;
                }
            })
            .join()
            .unwrap()
        });
        add();
        add();
    }
    assert!(x == 1);
}
