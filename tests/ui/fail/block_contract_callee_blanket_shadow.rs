//@compile-flags: -C debug-assertions=off
// A parameter without a type is refused: a type parameter without bounds would give the copy a
// blanket impl's method that the inherent method of the same name shadows in place.
use thrust_macros::block_contract;
trait K {
    fn k(&self) -> i64 {
        2
    }
}
impl<T> K for T {}
struct S;
impl S {
    fn k(&self) -> i64 {
        1
    }
}
fn main() {
    let s = S;
    let y = block_contract!(
        |s| -> i64 //~ ERROR: a parameter has its variable's type written
        requires(true),
        ensures(result == 2),
        { s.k() }
    );
    assert!(y == 2);
}
