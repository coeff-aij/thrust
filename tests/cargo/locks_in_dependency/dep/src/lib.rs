use std::sync::{Mutex, MutexGuard};

pub struct Counter {
    count: Mutex<i64>,
}

pub struct Count<'a>(MutexGuard<'a, i64>);

pub fn new(count: i64) -> Counter {
    Counter { count: Mutex::new(count) }
}

pub fn lock(counter: &Counter) -> Count<'_> {
    Count(counter.count.lock().unwrap())
}

pub fn set(count: &mut Count<'_>, value: i64) {
    *count.0 = value
}

pub fn get(count: &Count<'_>) -> i64 {
    *count.0
}
