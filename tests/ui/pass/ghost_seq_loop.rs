//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{context, ensures, requires};
use thrust_models::{FnParam, Model};
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

struct Recorder {
    count: i64,
    hist: Ghost<Seq<Int>>,
}

impl Model for Recorder {
    type Ty = (Int, Seq<Int>);
}

#[context]
#[requires((*r).0 == 0 && (*r).1.len() == 0 && n >= 0)]
#[ensures((!r).1.len() == n)]
fn record_upto(r: &mut Recorder, n: i64) {
    let rr = r;
    let mut i = 0;
    while i < n {
        thrust_macros::invariant!(|rr: &mut Recorder, r: FnParam<&mut Recorder>, i: i64, n: i64|
            0 <= i && i <= n && (*rr).1.len() == i && !rr == !r.at_entry());
        rr.hist = thrust_macros::ghost!(|rr: &mut Recorder, i: i64| -> Seq<Int> {
            (*rr).1.push(i)
        });
        rr.count += 1;
        i += 1;
    }
}

fn main() {}
