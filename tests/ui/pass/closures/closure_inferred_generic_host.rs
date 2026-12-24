//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure whose parameter types, left out, are the host's type parameter `D`, which the host
// bounds by nothing: the driver puts `#[thrust_macros::context]` on the host, which gives the
// clauses, typed in the host, the `Model` bounds of `D`.

#[thrust_macros::requires(thrust_macros::pre!(f(x, y)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x, y), result))]
fn apply<A, B, R, F: Fn(A, B) -> R>(f: F, x: A, y: B) -> R {
    f(x, y)
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == d)]
fn g<D: Copy>(d: D, e: D) -> D {
    apply(#[thrust_macros::ensures(result == x)] |x, _y| x, d, e)
}

fn main() {
    let r = g(4i64, 5);
    assert!(r == 4);
}
