//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The guard writes an element of the array and the field beside it. The array is still the one that
// the check of `i` asks for.

#[thrust_macros::requires(i <= (*t).0.len() && j < (*t).0.len())]
#[thrust_macros::ensures(i == j && result == 7 || i != j && result == (*t).0[i])]
fn f(t: &mut ([i64; 2], i64), i: usize, j: usize) -> i64 {
    match t.0[i] {
        _ if {
            t.0[j] = 7;
            t.1 = 7;
            false
        } =>
        {
            0
        }
        x => x,
    }
}

fn main() {}
