//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Like `hash.rs`, for a derived `partial_cmp`.

use std::cmp::Ordering;
use std::marker::PhantomData;

use thrust_models::Model;

trait Take {
    fn take(x: i64);
}

struct Number;

impl Model for Number {
    type Ty = Number;
}

impl Take for Number {
    fn take(x: i64) {
        assert!(x >= 0);
    }
}

struct Key<T>(i64, PhantomData<T>);

impl<T> Model for Key<T> {
    type Ty = (<i64 as Model>::Ty, ());
}

impl<T> PartialEq for Key<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<T: Take + Model> PartialOrdSpec for Key<T> {
    #[thrust_macros::predicate]
    fn compares(self, other: Self, ord: Option<Ordering>) -> bool {
        (self.0 < other.0 && ord == Some(Ordering::Less))
            || (self.0 == other.0 && ord == Some(Ordering::Equal))
            || (self.0 > other.0 && ord == Some(Ordering::Greater))
    }

    fn compares_functional(a: &Self, b: &Self, x: Option<Ordering>, y: Option<Ordering>) {}
}

impl<T: Take> PartialOrd for Key<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        T::take(-1);
        if self.0 < other.0 {
            Some(Ordering::Less)
        } else if self.0 == other.0 {
            Some(Ordering::Equal)
        } else {
            Some(Ordering::Greater)
        }
    }
}

#[derive(PartialEq, PartialOrd)]
struct Outer(Key<Number>);

impl Model for Outer {
    type Ty = Outer;
}

fn main() {
    let order =
        Outer(Key::<Number>(1, PhantomData)).partial_cmp(&Outer(Key::<Number>(1, PhantomData)));
}
