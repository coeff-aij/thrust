//@compile-flags: -C debug-assertions=off -A unused-variables
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// The same contract used through a generic caller, instantiated at `&str` there.
#[derive(Clone, Copy)]
struct W<T>(T);
impl<T> Model for W<T> {
    type Ty = W<T>;
}

#[thrust::trusted]
#[requires(a == b)] //~ ERROR: cannot compare values of `W<&str>`
#[ensures(true)]
fn need_same<T: Copy>(a: W<T>, b: W<T>) {}

fn g<U: Copy>(x: W<U>, y: W<U>) {
    need_same(x, y)
}

fn main() {
    g(W("x"), W("y"));
}
