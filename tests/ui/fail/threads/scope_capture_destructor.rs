//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

struct Reset<'a>(&'a mut i64);

impl Drop for Reset<'_> {
    fn drop(&mut self) {
        *self.0 = 7;
    }
}

// The thread drops what its closure captured, whose destructor writes to `x`.
fn main() {
    let mut x: i64 = 0;
    {
        let reset = Reset(&mut x);
        let read = move || {
            let _r = &reset;
        };
        thread::scope(|s| {
            s.spawn(read);
        });
    }
    assert!(x == 0);
}
