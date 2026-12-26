//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `again` calls itself at `Y = Number`, where `Id<Y>` has a `Model`, and only takes the value: what the
// model states of it is more than the body, checked over `Y`, knows and needs.

use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

struct Id<X>(X);

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[thrust::callable]
fn again<X, Y>(x: X, id: Id<Y>, n: u32) {
    if n > 0 {
        again::<X, Number>(x, Id(Number(1)), n - 1);
    }
}

fn main() {
    again(1, Id(true), 3);
}
