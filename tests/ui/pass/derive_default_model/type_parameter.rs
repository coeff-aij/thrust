//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `instance.rs`, with a `default` written by hand, called at a type parameter.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    #[requires(true)]
    #[ensures(result.0 == 1)]
    fn default() -> Self {
        Number(1)
    }
}

struct Id<X>(X);

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*id).0.0 >= 0)]
#[ensures(true)]
fn needs(id: &Id<Number>) {}

impl<X: Default> Default for Id<X> {
    fn default() -> Self {
        Id(X::default())
    }
}

fn make<T: Default>() -> T {
    T::default()
}

fn main() {
    let id: Id<Number> = make();
    needs(&id);
}
