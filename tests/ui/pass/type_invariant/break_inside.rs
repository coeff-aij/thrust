//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// The invariant is a contract of the function, not a refinement of the type behind the `&mut`:
// `swap` breaks it between its writes through borrows of the fields and restores it before its
// exit (Creusot's guide, "Type invariants").
struct SumTo10 {
    a: i64,
    b: i64,
}

impl Model for SumTo10 {
    type Ty = Self;
}

#[thrust_macros::context]
impl Invariant for SumTo10 {
    #[thrust_macros::predicate]
    fn invariant(self) -> bool {
        self.a + self.b == 10
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn swap(s: &mut SumTo10) {
    let a = &mut s.a;
    let t = *a;
    *a = s.b;
    let b = &mut s.b;
    *b = t;
}

fn main() {
    let mut s = SumTo10 { a: 3, b: 7 };
    swap(&mut s);
}
