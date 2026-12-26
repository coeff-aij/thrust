//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `fail/model_of_instance/bound.rs`, where the values given are ones taken at the instance.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Small {}

trait Part {
    type Of;
}

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

impl Small for Number {}

impl Small for u8 {}

impl Part for Number {
    type Of = u8;
}

struct Id<X>(X);

impl<X: Small> Model for Id<X> {
    type Ty = (<u64 as Model>::Ty,);
}

#[requires((*id).0 >= 0)]
#[ensures(true)]
fn needs_id(id: &Id<Number>) {}

impl<X> Id<X> {
    #[thrust::callable]
    fn put(&mut self, id: Id<X>) {
        *self = id;
    }
}

struct Has<X>(X);

impl<X: Part> Model for Has<X>
where
    X::Of: Small,
{
    type Ty = (<u64 as Model>::Ty,);
}

#[requires((*has).0 >= 0)]
#[ensures(true)]
fn needs_has(has: &Has<Number>) {}

#[thrust::callable]
fn same<X>(has: Has<X>) -> Has<X> {
    has
}

#[thrust::callable]
fn put(mut id: Id<Number>) {
    id.put(Id(Number(1)));
    needs_id(&id);
}

fn main() {
    needs_has(&same(Has(Number(1))));
}
