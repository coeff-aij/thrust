//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/block_contract_self_param.rs`: the block's `ensures` claims more of `self`
// than its `requires` gives, so the hoisted function's check fails.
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
            ensures(0 <= result && self.c == 1),
            { self.c + n }
        )
    }
}
fn main() {
    let c = Calc { c: 1 };
    let _ = c.step(2);
}
