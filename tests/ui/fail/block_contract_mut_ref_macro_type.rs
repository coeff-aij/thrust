//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A `&mut` parameter whose type a `macro_rules!` passes as `$t:ty` is a `&mut` parameter: not
// written `mut`, it is not written through, and its value is kept after the block.
macro_rules! read_through {
    ($r:ident: $t:ty) => {
        #[thrust_macros::ensures(result == *$r)]
        thrust_macros::block_contract!(|$r: $t| -> i64 { *$r })
    };
}
fn main() {
    let mut a = 3i64;
    let r = &mut a;
    let v = read_through!(r: &mut i64);
    *r += v;
    assert!(a == 3);
}
