//@compile-flags: -C debug-assertions=off

trait Tr {
    fn m(&self, x: i32) -> i32;
}

struct S;

impl Tr for S {
    #[thrust::trusted]
    fn m(&self, x: i32) -> i32 { //~ ERROR: `#[thrust::trusted]` needs both `requires` and `ensures`
        x
    }
}

fn main() {
    let _ = S.m(1);
}
