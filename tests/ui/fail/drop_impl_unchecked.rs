//@compile-flags: -C debug-assertions=off

// A destructor is verified, since Rust runs it wherever a value is dropped: it cannot be trusted
// or unreachable.

struct Trusted(i32);

impl Drop for Trusted {
    #[thrust::trusted]
    #[thrust::callable]
    fn drop(&mut self) {} //~ ERROR: a `Drop::drop` takes no `requires` or `ensures`
    //~^ ERROR: a `Drop::drop` cannot be `#[thrust::trusted]` or `#[thrust::unreachable]`
}

struct Unreachable(i32);

impl Drop for Unreachable {
    #[thrust::unreachable]
    fn drop(&mut self) {} //~ ERROR: a `Drop::drop` takes no `requires` or `ensures`
    //~^ ERROR: a `Drop::drop` cannot be `#[thrust::trusted]` or `#[thrust::unreachable]`
}

fn main() {
    let _t = Trusted(0);
    let _u = Unreachable(0);
}
