//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};

trait Set {
    #[thrust::callable]
    fn set(&mut self, value: i64);
}

struct Slot<'a>(MutexGuard<'a, i64>);

impl Set for Slot<'_> {
    fn set(&mut self, value: i64) {
        *self.0 = value;
    }
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    {
        let mut slot: Box<dyn Set + '_> = Box::new(Slot(count.lock().unwrap()));
        slot.set(-1); //~ ERROR: would change or release it without a check
    }
    assert!(*count.lock().unwrap() > 0);
}
