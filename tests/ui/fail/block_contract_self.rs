//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A block in a method of a generic impl takes the receiver as a parameter named `self` (the
// function the block is hoisted into takes it as its receiver) and names a predicate of the
// impl by `Self::`. The receiver keeps its model, `C`'s (the `Model` impl below), in the
// method: a formula relates it to the receiver's field, of type `C`.
// The block's `ensures` at `n - 1` is refuted.
#[derive(Clone, Copy)]
pub struct Calc<C> {
    c: C,
}
impl<C: thrust_models::Model> thrust_models::Model for Calc<C> {
    type Ty = <C as thrust_models::Model>::Ty;
}
#[thrust_macros::predicate]
fn either<C: thrust_models::Model<Ty: PartialEq>>(a: C, b: C) -> bool {
    a == b || b == b
}
#[thrust_macros::context]
impl<C: Copy + thrust_models::Model<Ty: PartialEq>> Calc<C> {
    #[thrust_macros::predicate]
    fn below(calc: Calc<C>, n: i64) -> bool {
        0 <= n
    }
    #[thrust_macros::requires(0 <= n)]
    #[thrust_macros::ensures(0 <= result)]
    fn step(&self, n: i64) -> i64 {
        let (c, m) = thrust_macros::block_contract!(
            |self: &Self, n: i64| -> (C, i64)
            requires(Self::below(*self, n)),
            ensures(Self::below(*self, result.1)),
            {
                let c = self.c;
                let m = n - 1;
                (c, m)
            }
        );
        thrust_macros::proof_assert!(|self: &Calc<C>, c: C| either::<C>(*self, c));
        m
    }
}
fn main() {}
