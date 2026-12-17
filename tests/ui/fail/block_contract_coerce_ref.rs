//@compile-flags: -C debug-assertions=off
// wrong twin: param `r: &i64` for an outer `&mut i64`; inline dispatches to the `&mut` impl (1).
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
    let v = block_contract!( //~ ERROR: mismatched types
        |r: &i64| -> i64 requires(true), ensures(result == 0), { r.which() }
    );
    assert!(v == 0);
}
