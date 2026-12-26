//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// The check of `a[i]` comes before the match, which finds an array in some cases only.

#[thrust_macros::requires(i < 2 || o == None)]
#[thrust_macros::ensures(true)]
fn f(a: &[i64; 2], o: Option<[i64; 2]>, i: usize) -> i64 {
    let _ = a[i];
    match o {
        Some(x) => x[i],
        None => 0,
    }
}

fn main() {}
