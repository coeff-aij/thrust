//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// As `written_by_trusted.rs`, with the `&mut` in a payload of an enum. The range is not assumed inside
// a payload, so the value may be built, and what is there in the end is not known.
enum Slot<'a, T> {
    Held(&'a mut T),
    Empty,
}

struct S<'a>(Slot<'a, i64>);

impl<'a> Model for S<'a> {
    type Ty = (Slot<'a, <u64 as Model>::Ty>,);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn write(s: S<'_>) {
    if let Slot::Held(x) = s.0 {
        *x = -1;
    }
}

fn main() {
    let mut x = 1i64;
    write(S(Slot::Held(&mut x)));
    assert!(x >= 0);
}
