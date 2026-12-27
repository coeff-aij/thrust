//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};

trait Change {
    fn change(&mut self);
}

impl Change for MutexGuard<'_, i64> {
    fn change(&mut self) {
        **self = -1;
    }
}

struct Slot<T: Change>(Option<T>);

impl<T: Change> Drop for Slot<T> {
    fn drop(&mut self) {
        if let Some(mut value) = self.0.take() {
            value.change();
        }
    }
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    {
        let _slot = Slot(Some(count.lock().unwrap()));
    }
    assert!(*count.lock().unwrap() > 0);
}
