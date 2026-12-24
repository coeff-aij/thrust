//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `Vec::insert` takes the index one past the last element, and panics at any later one.
fn main() {
    let mut v: Vec<i64> = Vec::new();
    v.push(1);
    v.insert(2, 2);
}
