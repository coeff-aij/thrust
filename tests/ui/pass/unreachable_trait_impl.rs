//@check-pass
//@compile-flags: -C debug-assertions=off

// On a trait impl's method, `#[thrust::unreachable]` is the method's own contract, as one written
// under `#[thrust_macros::context]`: allowed where the trait writes none.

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

fn main() {}
