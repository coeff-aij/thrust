//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Like `hash.rs`, with a derived `hash` that a generic derived `hash` runs, called from a generic function.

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
enum Inner {
    Holds(Key<Number>),
    Empty,
}

#[derive(Hash)]
struct Outer<V>(V);

#[thrust::callable]
fn run<H: Hasher + Model>(state: &mut H) {
    Outer(Inner::Holds(Key::<Number>(1, PhantomData))).hash(state);
}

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
    run(&mut NullHasher);
}
