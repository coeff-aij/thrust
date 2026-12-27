//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_THREADS=1
// The model would give the result of an unjoined thread as an ordinary value, which a `ghost!` may read.
use std::thread;
use thrust_macros::{ensures, ghost, requires};
use thrust_models::model::Int;
use thrust_models::{Ghost, Model};

struct Task(thread::JoinHandle<i64>);

impl Model for Task { //~ ERROR: has no `model::Mut<_>` or `model::Final<_>`
    type Ty = Option<Int>;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == !handle)]
fn task(handle: thread::JoinHandle<i64>) -> Task {
    Task(handle)
}

fn main() {
    let task = task(thread::spawn(|| 5i64));
    let _g: Ghost<Option<Int>> = ghost!(|task: Task| -> Option<Int> { task });
}
