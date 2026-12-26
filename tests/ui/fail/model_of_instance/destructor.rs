//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The destructor that `outer` runs is analyzed as a part of it, and hands an `Id<X>` to an impl.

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
    fn take(id: Id<Self>);

    #[thrust::callable]
    fn copy(&self) -> Self;
}

impl Take for Number {
    fn take(id: Id<Number>) {
        needs(&id);
    }

    fn copy(&self) -> Number {
        Number(self.0)
    }
}

struct OnDrop<X: Take>(X);

impl<X: Take> Drop for OnDrop<X> {
    fn drop(&mut self) {
        X::take(Id(self.0.copy()));
    }
}

#[thrust::callable]
fn outer<X: Take>(x: X) {
    let _guard = OnDrop(x);
}

fn main() {
    outer(Number(-1));
}
