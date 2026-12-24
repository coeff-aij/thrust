//@compile-flags: -C debug-assertions=off -A unused-variables
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// The `requires` side: `a == b` at `W<&str>` would hold of any two values.
#[derive(Clone, Copy)]
struct W<T>(T);
impl<T> Model for W<T> {
    type Ty = W<T>;
}

#[thrust::trusted]
#[requires(a == b)] //~ ERROR: cannot compare values of `W<&str>`
#[ensures(true)]
fn need_same<T: Copy>(a: W<T>, b: W<T>) {}

fn main() {
    need_same(W("x"), W("y"));
}
