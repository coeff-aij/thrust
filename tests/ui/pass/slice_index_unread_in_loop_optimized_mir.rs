//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The arm reads `a[k]` after the check of `b[k]`, whose element is never read, and the loop leads
// back to the check of `a[k]`.

#[thrust_macros::requires(k < (*a).len() && k < (*b).len())]
fn f(a: &[i64], b: &[i64], k: usize, n: i64) -> i64 {
    let mut last = 0;
    let mut j = 0;
    while j < n {
        match a[k] {
            x if {
                let _ = b[k];
                true
            } =>
            {
                last = x
            }
            _ => {}
        }
        j += 1;
    }
    last
}

fn main() {}
