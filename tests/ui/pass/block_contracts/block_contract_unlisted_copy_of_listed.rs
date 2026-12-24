//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `fail/block_contracts/block_contract_unlisted_copy_of_listed.rs`: the copy of the
// listed variable is not named like a function of the module, and the body calls the module's
// `foo`.
fn foo(a: i64) -> i64 {
    a + 10
}

fn host<F: Fn(i64) -> i64 + Copy>(f: F) -> i64 {
    let copy = f;
    let _ = &copy;
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 11)]
    thrust_macros::block_contract!(|f: F| -> i64 { foo(1) })
}

fn main() {}
