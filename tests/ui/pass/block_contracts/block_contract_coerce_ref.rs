//@check-pass
//@compile-flags: -C debug-assertions=off
use thrust_macros::block_contract;
trait Which { fn which(self) -> i64; }
impl Which for &i64 {
    fn which(self) -> i64 { 0 }
}
impl Which for &mut i64 {
    fn which(self) -> i64 { 1 }
}
fn main() {
    let mut a = 0i64;
    let r = &mut a;
    let v = block_contract!(
        |r: &mut i64| -> i64 requires(true), ensures(result == 1), { r.which() }
    );
    assert!(v == 1);
}
