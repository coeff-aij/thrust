//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/trust/unreachable_default_method.rs`: `g`'s call of the trait method, whose
// contract is `requires(false)`, is reached.

trait Tr {
    #[thrust::unreachable]
    fn d(&self) -> i32 {
        unimplemented!()
    }
}

struct S;

impl Tr for S {
    fn d(&self) -> i32 {
        1
    }
}

fn g<T: Tr>(x: &T) -> i32 {
    x.d()
}

fn main() {
    g(&S);
}
