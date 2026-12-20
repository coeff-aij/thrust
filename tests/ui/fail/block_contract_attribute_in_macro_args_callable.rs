//@no-rustfix
//@compile-flags: -C debug-assertions=off
// `#[thrust::callable]` on a `block_contract!` call in the arguments of another macro is not read:
// Thrust does not look inside the arguments, and rustc drops the inert attribute, so the block
// would be verified. It is refused.
macro_rules! twice {
    ($e:expr) => {
        $e + $e
    };
}

fn big(n: i64) -> i64 {
    n + 1
}

fn host(n: i64) -> i64 {
    twice!(
        #[thrust::callable] //~ ERROR: this attribute is not read
        thrust_macros::block_contract!(|n: i64| -> i64 ensures(result > 0), { big(n) })
    )
}

fn main() {
    host(1);
}
