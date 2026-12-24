//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A trusted block of constant value whose contract its body does not meet (`0`,
// `ensures(result == 1)`), its value not used: the contract describes only the block's value, so
// the division by the zero the code after it writes is still checked.
#[allow(unconditional_panic)]
fn main() {
    #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 1)]
    thrust_macros::block_contract!(|| -> i64 { 0 });
    let d: i64 = 0;
    let _q = 10 / d;
}
