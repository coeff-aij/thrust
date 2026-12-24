//@compile-flags: -C debug-assertions=off

#[thrust::trusted]
fn f(x: i32) -> i32 { //~ ERROR: `#[thrust::trusted]` needs both `requires` and `ensures`
    x
}

fn main() {
    let _ = f(1);
}
