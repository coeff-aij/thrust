//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// The check of `b[i]` asks for `b`, not for the array of equal length that is read after it.

#[thrust_macros::requires(i < (*b).len() && (!c || i < (*t).0.len()))]
#[thrust_macros::ensures(!c || result == (*t).0[i])]
fn f<const N: usize>(t: &([i64; N], i64), b: &[i64; N], i: usize, c: bool) -> i64 {
    let _ = b[i];
    if c {
        t.0[i]
    } else {
        0
    }
}

fn main() {}
