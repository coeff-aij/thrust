//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A block in a method takes the receiver as a parameter named `self`: the block reads it as
// the method does, and the function the block is hoisted into takes it as its receiver.
pub struct Calc {
    c: i64,
}
impl thrust_models::Model for Calc {
    type Ty = Calc;
}
#[thrust_macros::context]
impl Calc {
    #[thrust_macros::requires(0 <= n && 0 <= self.c)]
    #[thrust_macros::ensures(0 <= result)]
    fn step(&self, n: i64) -> i64 {
        thrust_macros::block_contract!(
            |self: &Self, n: i64| -> i64
            requires(0 <= n && 0 <= self.c),
            ensures(0 <= result && self.c <= result),
            { self.c + n }
        )
    }
}
fn main() {
    let c = Calc { c: 1 };
    let _ = c.step(2);
}
