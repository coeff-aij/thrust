//@check-pass
//@compile-flags: -C debug-assertions=off

// As `fail/model_of_instance/closure_const.rs`, where the closure keeps the range.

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
    let f = |y: i64| F(if y > 0 { y } else { 0 });
    f(x)
}

fn main() {
    needs(&make::<2>(-1));
}
