//@compile-flags: -C debug-assertions=off
// The branch marker of `block_contract!` is read as true only where the macro's expansion calls
// it: a call or a function pointer the user writes, in the host or in a block, is an error, as
// Thrust would skip code that runs.
use thrust_macros::block_contract;
fn main() {
    if crate::thrust_models::__block_contract_branch() { //~ ERROR: `__block_contract_branch` is the branch of a `block_contract!` block
    } else {
        assert!(false);
    }
    let branch: fn() -> bool = crate::thrust_models::__block_contract_branch; //~ ERROR: `__block_contract_branch` is the branch of a `block_contract!` block
    if branch() {
    } else {
        assert!(false);
    }
    block_contract!(
        || -> ()
        {
            if crate::thrust_models::__block_contract_branch() { //~ ERROR: `__block_contract_branch` is the branch of a `block_contract!` block
            } else {
                assert!(false);
            }
        }
    );
}
