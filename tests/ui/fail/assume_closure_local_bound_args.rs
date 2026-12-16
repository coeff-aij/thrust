//@compile-flags: -C debug-assertions=off
// A declared type parameter must be met by the closure it stands for: this one takes an `i32`.
use thrust_macros::assume;
use thrust_models::{Model, model::Closure};
pub struct Wrap<F> {
    n: i64,
    f: F,
}

impl<F> Model for Wrap<F> {
    type Ty = (<i64 as Model>::Ty, Closure<F>);
}

fn run(n: i64) -> i64 {
    let w = Wrap { n, f: |x: i32| x as i64 };
    assume!(<P: Fn(i64) -> i64> |w: Wrap<P>| true); //~ ERROR: `P` stands for
    w.n
}

fn main() {
    let _ = run(1);
}
