//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trait method without a written contract gives its impls none: a generic caller is checked at
// the impl each instance resolves to, here only `T`'s, which accepts the call.

trait Tr {
    fn m(&self) -> i32;
}

struct S;

impl Tr for S {
    #[thrust::unreachable]
    fn m(&self) -> i32 {
        unimplemented!()
    }
}

struct T;

impl Tr for T {
    fn m(&self) -> i32 {
        1
    }
}

fn g<U: Tr>(x: &U) -> i32 {
    x.m()
}

fn main() {
    let _ = S;
    g(&T);
}
