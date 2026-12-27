//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The `Model` is written for an associated type that is the struct.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

trait To {
    type Out;
}

struct A;

impl To for A {
    type Out = V;
}

#[derive(Default)]
struct V(Number);

impl Model for <A as To>::Out {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*v).0.0 >= 0)]
#[ensures(true)]
fn needs(v: &V) {}

fn main() {
    let v = V::default();
    needs(&v);
}
