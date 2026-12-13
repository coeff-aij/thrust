//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// The final value of a borrow that outlives the call is not ensured to keep the invariant: the
// caller breaks it through the result and then passes the value on.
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
    r.0 = 3;
    twice(&e);
}
