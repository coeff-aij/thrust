//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

// The model of a type that keeps a thread's handle has the thread's result as a final value.
use std::thread;
use thrust_macros::{ensures, ghost, requires};
use thrust_models::model::{Final, Int};
use thrust_models::{Ghost, Model};

struct Task(thread::JoinHandle<i64>);

impl Model for Task {
    type Ty = Final<Option<Int>>;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == handle)]
fn task(handle: thread::JoinHandle<i64>) -> Task {
    Task(handle)
}

fn main() {
    let task = task(thread::spawn(|| 5i64));
    let _g: Ghost<Final<Option<Int>>> = ghost!(|task: Task| -> Final<Option<Int>> { task });
}
