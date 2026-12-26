//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// Optimized MIR takes the element out of the variant itself, `(*o as Some).0[i]`. The match has
// found the array before the check, whatever the guard tests after it.

#[thrust_macros::requires(match *o { Some(a) => i <= a.len(), None => true })]
#[thrust_macros::ensures(true)]
fn f(o: &Option<[i64; 2]>, i: usize, c: bool) -> i64 {
    match o {
        Some(a) => match a[i] {
            _ if c => 0,
            x => x,
        },
        None => 0,
    }
}

fn main() {}
