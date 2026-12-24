//@check-pass
//@compile-flags: -C debug-assertions=off

// `#[thrust::unreachable]` is `#[thrust::trusted]` with `requires(false)` and `ensures(true)`: a call
// of `helper` on a path no input reaches is accepted.

#[thrust::unreachable]
fn helper(_x: i32) -> i32 {
    unimplemented!()
}

fn main() {
    let x = 1;
    if x < 0 {
        helper(x);
    }
}
