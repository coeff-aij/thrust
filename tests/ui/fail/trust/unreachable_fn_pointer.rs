//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The twin of `pass/trust/unreachable_fn_pointer.rs`: `helper`, whose precondition is `false`, is
// handed to the trusted `t` as a function pointer, which must accept every argument, on whatever
// path it is made.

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
    t(helper);
}
