//@compile-flags: -C debug-assertions=off
// `pre!` passes each argument at the closure's argument type. `B` has `A`'s field types in the
// other order, so passing a `B` where `g` takes an `A` would read `b.y` as `a.x`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
struct A {
    x: i64,
    y: i64,
}

impl Model for A {
    type Ty = A;
}

struct B {
    y: i64,
    x: i64,
}

impl Model for B {
    type Ty = B;
}

#[thrust::trusted]
#[requires(thrust_macros::pre!(g(b)))] //~ ERROR: `pre!` passes a value of type `B` where the callee takes `A`
#[ensures(true)]
fn apply<G: Fn(A)>(g: G, b: B) {}

fn main() {
    apply(|a: A| assert!(a.x == 0), B { y: 0, x: 1 });
}
