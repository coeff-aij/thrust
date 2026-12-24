//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `::thrust_macros::block_contract!` with attributes is Thrust's macro in the attribute form.
use thrust_macros::ensures;

#[ensures(result == 1)]
fn host() -> i64 {
    #[ensures(result == 1)]
    ::thrust_macros::block_contract!(|| -> i64 { 1 })
}

fn main() {
    assert!(host() == 1);
}
