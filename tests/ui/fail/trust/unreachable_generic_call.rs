//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/trust/unreachable_generic_call.rs`: `g` runs at `S`, whose `m` must not be
// reached.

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
    g(&S);
}
