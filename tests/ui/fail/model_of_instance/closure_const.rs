//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A closure of a function with a const parameter, which no solver but the default one is needed for:
// `F<2>` has a `Model`, and what the closure gives is not in the range it states.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct F<const N: usize>(i64);

impl Model for F<2> {
    type Ty = (<u64 as Model>::Ty,);
}

#[requires((*f).0 >= 0)]
#[ensures(true)]
fn needs(f: &F<2>) {}

#[thrust::callable]
fn make<const N: usize>(x: i64) -> F<N> {
    let f = |y: i64| F(y);
    f(x)
}

fn main() {
    needs(&make::<2>(-1));
}
