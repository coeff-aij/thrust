//@compile-flags: -C debug-assertions=off

// std.rs's `next` contract holds of every `IteratorSpec` type, which is sound only where the
// type's `Iterator` impl is checked against it. `RangeFrom`'s is std's, which Thrust does not
// check, so this impl would let the assertion below verify, though `next` returns `Some(5)`.
use thrust_models::model::{Int, Seq};

#[thrust_macros::context]
impl IteratorSpec for core::ops::RangeFrom<i64> {
//~^ ERROR: is implemented only where the crate implements the std trait it extends
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        true
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        visited.len() == 0
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        true
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(a: &Self, ab: Seq<Int>, b: &Self, bc: Seq<Int>, c: &Self) {}
}

fn main() {
    let mut r = 5i64..;
    assert!(r.next().is_none());
}
