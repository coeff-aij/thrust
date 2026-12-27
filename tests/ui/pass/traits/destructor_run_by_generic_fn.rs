//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `eat` drops a value of its type parameter, which runs the destructor of `Guard<Number>`.

use std::marker::PhantomData;

use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

trait Take: Sized {
    #[thrust::callable]
    fn take(x: i64);
}

impl Take for Number {
    fn take(x: i64) {
        assert!(x >= 0 || x < 0);
    }
}

struct Guard<T: Take>(PhantomData<T>);

impl<T: Take> Drop for Guard<T> {
    fn drop(&mut self) {
        T::take(1)
    }
}

#[thrust::callable]
fn eat<T>(_t: T) {}

fn main() {
    eat(Guard::<Number>(PhantomData));
}
