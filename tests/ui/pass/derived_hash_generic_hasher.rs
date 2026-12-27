//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As `fail/derived_hash_generic_hasher.rs`, where `take` accepts every argument, or the
// trait states what it accepts, which the hasher then meets over its type parameter.

use std::hash::{Hash, Hasher};

use thrust_macros::{ensures, requires};

trait Take {
    fn take(x: i64);
}

trait TakeFrom {
    #[requires(x >= -5)]
    #[ensures(true)]
    fn take_from(x: i64);
}

struct Number;

impl Take for Number {
    fn take(x: i64) {
        assert!(x >= 0 || x < 0);
    }
}

impl TakeFrom for Number {
    fn take_from(x: i64) {
        assert!(x >= -5);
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

struct TaggedFrom<T>(T);

impl<T: TakeFrom> Hasher for TaggedFrom<T> {
    fn finish(&self) -> u64 {
        0
    }
    fn write(&mut self, bytes: &[u8]) {
        T::take_from(-1);
    }
}

#[derive(Hash)]
struct Outer(i64);

fn main() {
    Outer(1).hash(&mut Tagged(Number));
    Outer(1).hash(&mut TaggedFrom(Number));
}
