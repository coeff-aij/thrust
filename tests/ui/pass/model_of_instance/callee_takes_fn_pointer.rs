//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A function without a bound runs code of the instance through a function pointer that it takes.
// `first` hands `x` to none.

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
fn give<X>(id: Id<X>, f: fn(Id<X>)) {
    call(f, id);
}

#[thrust::callable]
fn give_job<X>(id: Id<X>, f: fn(Id<X>)) {
    let job = Job { f, t: id };
    job.run();
}

#[thrust::callable]
fn first<T>(f: fn(i64), n: i64, _: T) {
    f(n);
}

#[thrust::callable]
fn give_first<X>(x: X, f: fn(i64)) {
    first(f, 1, Id(x));
}

#[thrust::callable]
fn count(_: i64) {}

fn main() {
    give(Id(Number(1)), sink);
    give_job(Id(Number(1)), sink);
    give_first(Number(-1), count);
}
