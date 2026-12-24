//@compile-flags: -C debug-assertions=off
// The branch marker of `block_contract!` in a contract formula is the error a call of it the user
// writes elsewhere is.
#[thrust_macros::requires(crate::thrust_models::__block_contract_branch())] //~ ERROR: `__block_contract_branch` is the branch of a `block_contract!` block
#[thrust_macros::ensures(true)]
fn f() {}
fn main() {
    f();
}
