//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The guard writes the element behind a second bounds check of the same index, and joins the arm
// that is reached from the first check alone.

#[thrust_macros::requires(i < (*v).len() && (*v)[i].0 == 0)]
#[thrust_macros::ensures(result == (*v)[i].1)]
fn f(v: &mut [(i64, i64)], i: usize) -> i64 {
    match v[i] {
        (0, _)
            if {
                v[i].1 = 5;
                false
            } =>
        {
            0
        }
        (_, y) => y,
    }
}

fn main() {}
