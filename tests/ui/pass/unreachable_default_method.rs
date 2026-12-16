//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An unreachable default method gives the trait method the contract `requires(false)`, which every
// impl takes, also one that overrides the default: a call of it must be unreachable, as `g`'s is.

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
    let x = 1;
    if x < 0 {
        g(&S);
    }
}
