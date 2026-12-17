//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// The copy renames the block's `self` parameter, but not the `self` of a method declared in the
// body, which is that method's own.
#[derive(Clone, Copy)]
pub struct Counter;
impl thrust_models::Model for Counter {
    type Ty = Self;
}
impl Counter {
    fn next(&self, n: i64) -> i64 {
        thrust_macros::block_contract!(
            |self: &Self, n: i64| -> i64
            requires(0 <= n && n < 100),
            ensures(result == n + 2),
            {
                struct One;
                impl One {
                    fn get(&self) -> i64 {
                        1
                    }
                }
                let _ = self;
                n + One.get()
            }
        )
    }
}
fn main() {
    let c = Counter;
    assert!(c.next(1) == 2);
}
