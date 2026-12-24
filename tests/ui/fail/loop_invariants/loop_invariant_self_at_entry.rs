//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A loop invariant names the receiver's value on entry the same way it names any
// other parameter's: a `FnParam<..>` binder called `self`, read with `at_entry()`.
// The loop carries a rebinding of the receiver, so the invariant needs both that
// loop-carried value and the entry value to tie the two prophecies together.
use thrust_macros::{ensures, requires};
use thrust_models::{FnParam, Model};
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> bool {
    unimplemented!()
}

#[derive(PartialEq, Clone, Copy)]
struct Counter {
    value: i64,
}

impl Model for Counter {
    type Ty = Counter;
}

impl Counter {
    #[requires(true)]
    #[ensures((!self).value >= (*self).value)]
    fn climb(&mut self) {
        let s = self;
        while rand() {
            thrust_macros::invariant!(|s: &mut Counter, self: FnParam<&mut Self>|
                (*s).value >= (*self.at_entry()).value && !s == !self.at_entry());
            s.value -= 1;
        }
    }
}

fn main() {
    let mut c = Counter { value: 3 };
    c.climb();
}
