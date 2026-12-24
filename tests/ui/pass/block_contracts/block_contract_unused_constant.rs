//@check-pass
//@compile-flags: -C debug-assertions=off
// Blocks of constant value whose value is not used, as a `let _` and as a statement: the
// constants the code after them writes keep their values (`k == 5`, and `d != 0` for `10 / d`).
fn main() {
    let _ = #[thrust::callable]
    #[thrust_macros::ensures(result > 0)]
    thrust_macros::block_contract!(|| -> i64 { 5 });
    let k: i64 = 5;
    assert!(k == 5);
    #[thrust::callable]
    #[thrust_macros::ensures(result > 0)]
    thrust_macros::block_contract!(|| -> i64 { 5 });
    let d: i64 = 5;
    let _q = 10 / d;
}
