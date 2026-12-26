//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// An element of an array is known by the model of its type, `Id` by that of a `u64`. That it is not
// negative is proved where the `Id` is built out of an `i64`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Id(i64);

impl Model for Id {
    type Ty = <u64 as Model>::Ty;
}

#[derive(Clone, Copy)]
struct Pair(i64, i64);

impl Model for Pair {
    type Ty = (<u64 as Model>::Ty, <i64 as Model>::Ty);
}

#[requires(true)]
#[ensures(*id >= 0)]
fn nonnegative(id: &Id) {}

#[requires(n >= 0)]
#[ensures(result >= 0)]
fn build(n: i64) -> i64 {
    let ids = [Id(n), Id(3)];
    nonnegative(&ids[0]);
    let pairs = [Pair(n, -1); 2];
    let boxed = vec![Some(Id(n))];
    n
}

fn main() {
    build(1);
}
