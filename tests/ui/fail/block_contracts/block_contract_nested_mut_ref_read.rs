//@compile-flags: -C debug-assertions=off
// A tuple holding a `&mut` is moved into the call as any argument is, so reading it after
// the block is rustc's error.
fn main() {
    let mut a = 0i64;
    let t = (&mut a, 0i64);
    #[thrust_macros::requires(*t.0 == 0)]
    #[thrust_macros::ensures(true)]
    thrust_macros::block_contract!(|t: (&mut i64, i64)| -> () { *t.0 = 5; });
    assert!(*t.0 == 0); //~ ERROR: use of moved value
}
