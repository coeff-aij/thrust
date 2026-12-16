//@compile-flags: -C debug-assertions=off
// A tuple holding a `&mut` is moved into the call as any argument is, so reading it after
// the block is rustc's error.
use thrust_macros::block_contract;
fn main() {
    let mut a = 0i64;
    let t = (&mut a, 0i64);
    block_contract!(
        |t: (&mut i64, i64)| -> () requires(*t.0 == 0), ensures(true), { *t.0 = 5; }
    );
    assert!(*t.0 == 0); //~ ERROR: use of moved value
}
