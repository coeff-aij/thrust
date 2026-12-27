//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `is_none` of a `Some` that holds a value without a model.

fn main() {
    let text = Some("a");
    assert!(text.is_none());
}
