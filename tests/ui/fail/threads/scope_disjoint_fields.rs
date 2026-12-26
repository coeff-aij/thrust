//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

struct Pair {
    left: i64,
    right: i64,
}

fn main() {
    let mut p = Pair { left: 1, right: 2 };
    let sum = thread::scope(|s| {
        let left = s.spawn(|| {
            p.left += 10;
            p.left
        });
        s.spawn(|| p.right += 20);
        left.join().unwrap()
    });
    assert!(sum == 11 && p.left == 11 && p.right == 2);
}
