//@error-in-other-file: Unsat
// A macro declares the host's local `const K = 1`, which the copy nested in the host sees as the
// block in place does, so the contract written for the module's `K = 2` does not hold. Without a
// local `K` it does: `pass/block_contracts/block_contract_local_item.rs`.
const K: i64 = 2;
macro_rules! local_k {
    () => {
        const K: i64 = 1;
    };
}

#[thrust_macros::context]
#[thrust_macros::ensures(result == x + 2)]
fn host(x: i64) -> i64 {
    local_k!();
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == x + 2)]
    thrust_macros::block_contract!(|x: i64| -> i64 { x + K })
}

fn main() {
    assert!(host(0) == 2);
}
