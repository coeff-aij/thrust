//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Derived methods that run a generic impl of the crate on a field, whose assumption, that `take` accepts every
// argument, holds at `Number`.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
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
        let y = x;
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

impl<T: Take> PartialEq for Key<T> {
    fn eq(&self, other: &Self) -> bool {
        T::take(-1);
        self.0 == other.0
    }
}

impl<T: Take> Clone for Key<T> {
    fn clone(&self) -> Self {
        T::take(-1);
        Key(self.0, PhantomData)
    }
}

impl<T: Take> Default for Key<T> {
    fn default() -> Self {
        T::take(-1);
        Key(0, PhantomData)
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

#[derive(Hash, PartialEq, PartialOrd, Clone, Default)]
struct Outer(Key<Number>);

impl Model for Outer {
    type Ty = Outer;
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
    let value = Outer(Key::<Number>(1, PhantomData));
    value.hash(&mut NullHasher);
    let copy = value.clone();
    assert!(value == copy);
    assert!(value <= copy);
    let order = value.partial_cmp(&copy);
    let default = Outer::default();
}
