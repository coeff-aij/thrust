//@compile-flags: -C debug-assertions=off
// A parameter without a type is refused: a type parameter without bounds would give the copy a
// blanket impl's method that the inherent method of the same name shadows in place.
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
    let y =
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(result == 2)]
        thrust_macros::block_contract!(|s| -> i64 { s.k() }); //~ ERROR: a parameter has its variable's type written
    assert!(y == 2);
}
