//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};

struct Account<'a> {
    balance: MutexGuard<'a, i64>,
    name: u32,
}

fn open(balance: &Mutex<i64>, name: u32) -> Option<Account<'_>> {
    let balance = balance.lock().unwrap();
    if name == 0 {
        return None;
    }
    Some(Account { balance, name })
}

// The guard is released where the value that owns it is dropped.
fn main() {
    let balance: Mutex<i64> = Mutex::new(3);
    if let Some(mut account) = open(&balance, 7) {
        *account.balance = 5;
        assert!(account.name == 7);
        let pair = (account, 1);
        assert!(pair.1 == 1);
    }
    let balance = *balance.lock().unwrap();
    assert!(balance == 3 || balance == 4);
}
