//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Like `hash.rs`, for a derived `eq`.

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

impl<T: Take> PartialEq for Key<T> {
    fn eq(&self, other: &Self) -> bool {
        T::take(-1);
        self.0 == other.0
    }
}

#[derive(PartialEq)]
struct Outer(Key<Number>);

impl Model for Outer {
    type Ty = Outer;
}

fn main() {
    let same = Outer(Key::<Number>(1, PhantomData)) == Outer(Key::<Number>(1, PhantomData));
}
