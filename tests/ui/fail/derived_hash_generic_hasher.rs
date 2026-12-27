//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A derived `hash` runs the methods of a generic hasher, which take the `take` of its parameter to
// accept every argument. That of `Number` does not, as where a method of the hasher is called.

use std::hash::{Hash, Hasher};

trait Take {
    fn take(x: i64);
}

struct Number;

impl Take for Number {
    fn take(x: i64) {
        assert!(x >= 0);
    }
}

struct Tagged<T>(T);

impl<T: Take> Hasher for Tagged<T> {
    fn finish(&self) -> u64 {
        0
    }
    fn write(&mut self, bytes: &[u8]) {
        T::take(-1);
    }
}

#[derive(Hash)]
struct Outer(i64);

fn main() {
    Outer(1).hash(&mut Tagged(Number));
}
