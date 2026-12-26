//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Arc;
use std::thread;

// `Pair` has no `Model` impl, so its `Arc` and its thread's result are modelled by its fields.
struct Pair {
    left: i64,
    right: i64,
}

fn main() {
    let pair = Arc::new(Pair { left: 1, right: 2 });
    let theirs = Arc::clone(&pair);
    let handle = thread::spawn(move || Pair {
        left: theirs.right,
        right: theirs.left,
    });
    let swapped = handle.join().unwrap();
    assert!(swapped.left == 2 && swapped.right == pair.right);
}
