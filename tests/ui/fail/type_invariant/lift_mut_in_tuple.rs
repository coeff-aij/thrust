//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// A `&mut` inside a value contributes the invariant of its current value only: nothing ensures the
// final value's, so `set_odd` may leave an odd value behind and the caller cannot conclude it.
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

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn set_odd(p: (&mut Even, u32)) {
    p.0 .0 = 1;
}

fn main() {
    let mut e = Even(2);
    set_odd((&mut e, 0));
    assert!(e.0 % 2 == 0);
}
