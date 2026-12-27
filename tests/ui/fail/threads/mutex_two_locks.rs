//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

fn move_one(from: &Mutex<i64>, to: &Mutex<i64>) {
    let mut from = from.lock().unwrap();
    let mut to = to.lock().unwrap();
    if *from > 0 {
        *from -= 1;
        *to -= 1;
    } else {
        *to = 0;
    }
}

// The first call sets `above` to 0, and the second one may do the same to `below`.
fn main() {
    let above: Mutex<i64> = Mutex::new(5);
    let below: Mutex<i64> = Mutex::new(-5);
    move_one(&below, &above);
    move_one(&above, &below);
    let (above, below) = (*above.lock().unwrap(), *below.lock().unwrap());
    assert!(above >= 0);
    assert!(below < 0);
}
