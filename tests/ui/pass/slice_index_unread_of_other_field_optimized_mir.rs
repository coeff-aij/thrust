//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The guard checks `i` against `t.1` and reads no element, and the arm reads `t.0[i]` after that
// check: the two fields are told apart.

#[thrust_macros::requires(i < (*(*t).0).len() && i < (*(*t).1).len())]
#[thrust_macros::ensures(result == (*(*t).0)[i])]
fn f(t: &(&[i64], &[i64]), i: usize) -> i64 {
    match t.0[i] {
        x if {
            let _ = t.1[i];
            true
        } =>
        {
            x
        }
        _ => 0,
    }
}

fn main() {}
