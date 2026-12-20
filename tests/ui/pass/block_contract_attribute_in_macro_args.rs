//@check-pass
//@compile-flags: -C debug-assertions=off
// A `block_contract!` call in the arguments of another macro, with a `requires` or `ensures`
// attribute: rustc expands the attribute on the call itself, which keeps the other attributes, so
// the block is trusted as written.
macro_rules! twice {
    ($e:expr) => {
        $e + $e
    };
}

fn big(n: i64) -> i64 {
    n + 1
}

#[thrust_macros::requires(0 < n && n < 100)]
#[thrust_macros::ensures(result > 0)]
fn host(n: i64) -> i64 {
    twice!(
        #[thrust::trusted]
        #[thrust_macros::ensures(result > 0)]
        thrust_macros::block_contract!(|n: i64| -> i64 requires(0 < n && n < 100), { big(n) })
   )
}

fn main() {
    assert!(host(1) > 0);
}
