//@compile-flags: -C debug-assertions=off

// `#[thrust::unreachable]` and `#[thrust::callable]` are each a whole contract, and contradict each
// other.

#[thrust::unreachable]
#[thrust::callable]
fn f() {} //~ ERROR: it takes no `requires`, `ensures` or `#[thrust::callable]`

fn g(b: bool) {
    if b {
        f();
    }
}

fn main() {
    g(false);
}
