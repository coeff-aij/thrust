//@check-pass
//@compile-flags: -C debug-assertions=off

// A function pointer handed to a trusted body must accept every argument, since that body may call
// it with any: `one` does.

#[thrust::unreachable]
fn helper(_x: i32) -> i32 {
    unimplemented!()
}

fn one(_x: i32) -> i32 {
    1
}

#[thrust::trusted]
#[thrust::callable]
fn t(f: fn(i32) -> i32) -> i32 {
    f(1)
}

fn main() {
    t(one);
}
