//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// The borrow of `x` outlives the call (the result has its lifetime), so the caller sets its final
// value and `pick`'s contract does not ensure its invariant: `twice`'s precondition holds by the
// caller's own write through the result. Creusot assumes the invariant of a borrow's final value
// where the borrow is made and checks it where the borrow ends; Thrust does not, which leaves the
// final value's invariant to what the caller knows.
struct Even(i64);

impl Model for Even {
    type Ty = Self;
}

#[thrust_macros::context]
impl Invariant for Even {
    #[thrust_macros::predicate]
    fn invariant(self) -> bool {
        self.0 % 2 == 0
    }
}

fn pick<'a>(x: &'a mut Even) -> &'a mut Even {
    x
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn twice(e: &Even) -> i64 {
    e.0 * 2
}

fn main() {
    let mut e = Even(0);
    let r = pick(&mut e);
    r.0 = 4;
    twice(&e);
}
