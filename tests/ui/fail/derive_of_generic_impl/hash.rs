//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A derived `hash` runs the generic `hash` of its field, which takes the `take` of its parameter to accept every
// argument. That of `Number` does not, as where `hash` is called on the field itself.

use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

use thrust_models::Model;

trait Take {
    fn take(x: i64);
}

struct Number;

impl Take for Number {
    fn take(x: i64) {
        assert!(x >= 0);
    }
}

struct Key<T>(i64, PhantomData<T>);

impl<T> Model for Key<T> {
    type Ty = (<i64 as Model>::Ty, ());
}

impl<T: Take> Hash for Key<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        T::take(-1);
    }
}

#[derive(Hash)]
struct Outer(Key<Number>);

struct NullHasher;

impl Model for NullHasher {
    type Ty = NullHasher;
}

impl Hasher for NullHasher {
    fn finish(&self) -> u64 {
        0
    }
    fn write(&mut self, bytes: &[u8]) {}
}

fn main() {
    Outer(Key::<Number>(1, PhantomData)).hash(&mut NullHasher);
}
