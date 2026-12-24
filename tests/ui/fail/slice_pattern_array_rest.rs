//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The middle of an array of four elements has two: were it given the length of the whole array, the
// two lengths would contradict each other and everything after the pattern would verify.
fn main() {
    let s = [1i64, 2, 3, 4];
    let [_, middle @ .., _] = &s;
    assert!(middle[1] == 4);
}
