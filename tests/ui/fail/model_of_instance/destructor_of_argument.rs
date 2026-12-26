//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The function that takes the value drops it, which runs code of the instance.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

struct Id<X>(X);

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*id).0.0 >= 0)]
#[ensures(true)]
fn needs(id: &Id<Number>) {}

trait Take: Sized {
    #[thrust::callable]
    fn take(id: &Id<Self>);
}

impl Take for Number {
    #[thrust::callable]
    fn take(id: &Id<Number>) {
        needs(id);
    }
}

struct OnDrop<X: Take>(Id<X>);

impl<X: Take> Drop for OnDrop<X> {
    fn drop(&mut self) {
        X::take(&self.0);
    }
}

#[thrust::callable]
fn eat<T>(_: T) {}

#[thrust::callable]
fn give<X: Take>(x: X) {
    eat(OnDrop(Id(x)));
}

fn main() {
    give(Number(-1));
}
