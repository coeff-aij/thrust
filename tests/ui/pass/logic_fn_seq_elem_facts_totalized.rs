//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A definition made total has the facts of its value's elements outside its domain too, as the
// value there is the fixed value of its result type (an empty sequence): `h2` calls the opaque
// `g2` at `x - 1`, which may be `-1`, and its value's elements still have their facts.
use thrust_models::model::{Seq, UInt};

mod m {
    use super::{Seq, UInt};
    #[thrust_macros::logic]
    #[thrust::opaque]
    pub fn g2(s: Seq<UInt>, x: u64) -> (u64, Seq<UInt>) {
        (x, s.push(x))
    }
}

#[thrust_macros::logic]
fn h2(x: u64) -> Seq<UInt> {
    m::g2(Seq::empty(), x - 1).1
}

#[thrust_macros::ensures(h2(x).len() >= 0)]
fn use_h2(x: u64) {}

fn main() {}
