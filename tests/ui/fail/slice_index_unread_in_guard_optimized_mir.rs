//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Optimized MIR compares with the lengths the function has read itself, in blocks before the
// checks: such a check does not say which slice it is of, and the check of `b[i]` stays.

#[thrust_macros::requires(true)]
fn f(a: &[i64], b: &[i64], i: usize) -> i64 {
    if i < a.len() && 0 < b.len() {
        match a[i] {
            x if {
                let _ = b[i];
                true
            } =>
            {
                x
            }
            _ => 0,
        }
    } else {
        0
    }
}

fn main() {}
