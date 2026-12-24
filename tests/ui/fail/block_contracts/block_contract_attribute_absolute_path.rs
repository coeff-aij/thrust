//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `::thrust_macros::block_contract!` with attributes is Thrust's macro in the attribute form: the
// block is 1, not 2.
use thrust_macros::ensures;

#[ensures(result == 2)]
fn host() -> i64 {
    #[ensures(result == 2)]
    ::thrust_macros::block_contract!(|| -> i64 { 1 })
}

fn main() {
    assert!(host() == 2);
}
