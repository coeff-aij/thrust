//@compile-flags: -C debug-assertions=off
// A type parameter of a block with a bound other than `Fn` is refused: the bound would pick the
// trait method in the copy while the body in place calls the inherent method of the same name.
use thrust_macros::block_contract;
struct S;
impl S {
    fn get(&self) -> i64 {
        1
    }
}
trait Get {
    fn get(&self) -> i64;
}
impl Get for S {
    fn get(&self) -> i64 {
        2
    }
}
fn main() {
    let s = S;
    let y = block_contract!(
        <P: Get> |s: P| -> i64 //~ ERROR: a type parameter of a block stands for a closure
        requires(true),
        ensures(result == 2),
        { s.get() }
    );
    assert!(y == 2);
}
