//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

struct Range {
    low: i64,
    high: i64,
}

impl thrust_models::Model for Range {
    type Ty = Self;
}

impl LockInvariant for Range {
    #[thrust_macros::predicate]
    fn lock_invariant(self) -> bool {
        self.low <= self.high
    }
}

fn widen(range: &Mutex<Range>, by: i64) {
    let mut range = range.lock().unwrap();
    if by != 0 {
        range.low -= by;
        range.high += by;
    }
}

fn main() {
    let range = Mutex::new(Range { low: 0, high: 0 });
    widen(&range, -3);
    let range = range.lock().unwrap();
    assert!(range.low <= range.high);
}
