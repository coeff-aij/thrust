//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// The host's local `const K = 1` shadows the module's `K = 2`, for the block in place and for the
// copy nested in the host alike, so the contract written for the module's `K` does not hold.
const K: i64 = 2;

#[thrust_macros::context]
#[thrust_macros::ensures(result == x + 2)]
fn host(x: i64) -> i64 {
    const K: i64 = 1;
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == x + 2)]
    thrust_macros::block_contract!(|x: i64| -> i64 { x + K })
}

fn main() {
    assert!(host(0) == 2);
}
