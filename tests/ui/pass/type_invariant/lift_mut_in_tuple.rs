//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// A `&mut` inside a value contributes the invariant of its current value: `read` assumes it. Its
// final value's is not lifted, since the holder of the reference sets it (Creusot lifts both).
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
#[thrust_macros::ensures(result % 2 == 0)]
fn read(p: (&mut Even, u32)) -> i64 {
    p.0 .0
}

fn main() {
    let mut e = Even(2);
    read((&mut e, 0));
}
