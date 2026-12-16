//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A block whose value is a constant: the code after it knows of the value what `ensures` says,
// as after a call, and not the constant, which MIR optimizations move past the block: `r == 5`
// does not follow.
fn main() {
    let r = #[thrust::callable]
    #[thrust_macros::ensures(result > 0)]
    thrust_macros::block_contract!(|| -> i64 { 5 });
    assert!(r == 5);
}
