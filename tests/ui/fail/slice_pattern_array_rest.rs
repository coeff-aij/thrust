//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The rest of an array of three elements has two: were it given the length of the whole array, the
// two lengths would contradict each other and everything after the pattern would verify.
fn main() {
    let s = [1i64, 2, 3];
    let [_, rest @ ..] = &s;
    assert!(rest[0] == 3);
}
