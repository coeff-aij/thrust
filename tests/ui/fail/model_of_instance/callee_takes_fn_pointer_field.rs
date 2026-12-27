//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `callee_takes_fn_pointer.rs`, with the pointer in a field.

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

#[thrust::callable]
fn call<T>(f: fn(T), t: T) {
    f(t);
}

struct Job<T> {
    f: fn(T),
    t: T,
}

impl<T> Job<T> {
    #[thrust::callable]
    fn run(self) {
        (self.f)(self.t);
    }
}

#[thrust::callable]
fn sink(id: Id<Number>) {
    needs(&id);
}

#[thrust::callable]
fn give<X>(x: X, f: fn(Id<X>)) {
    let job = Job { f, t: Id(x) };
    job.run();
}

fn main() {
    give(Number(-1), sink);
}
