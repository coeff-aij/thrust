//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A ghost may read a variable before it is borrowed and after the last use of the borrow, the
// current value through the borrow, and a part that is not borrowed through a `&`. The borrow of a
// method's receiver starts at the call, after its arguments.
use thrust_macros::{choose, context, ensures, ghost, proof_assert, requires};
use thrust_models::model::Int;
use thrust_models::{exists, Ghost, Model};

struct Counter {
    count: Ghost<Int>,
}

impl Model for Counter {
    type Ty = Self;
}

#[context]
impl Counter {
    #[requires(true)]
    #[ensures((!self).count == count)]
    fn set(&mut self, count: Ghost<Int>) {
        self.count = count;
    }
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let next = ghost!(|g: Ghost<Int>| -> Int { g + 1 });
    let old = std::mem::replace(&mut g, next);
    let r = &mut g;
    *r = choose!(|r: &mut Ghost<Int>| -> Int { exists(|n: Int| n == *r + 1) });
    let last = ghost!(|g: Ghost<Int>| -> Int { g + 1 });
    proof_assert!(|old: Ghost<Int>, last: Ghost<Int>| old == 0 && last == 3);

    let mut pair: (Vec<i64>, u8) = (Vec::new(), 3);
    let values = &mut pair.0;
    let second = &pair.1;
    let copy = ghost!(|second: &u8| -> Int { *second });
    values.push(1);
    proof_assert!(|copy: Ghost<Int>| copy == 3);

    let mut counter = Counter { count: ghost!(0) };
    counter.set(ghost!(|counter: Counter| -> Int { *counter.count + 1 }));
    proof_assert!(|counter: Counter| counter.count == 1);
}
