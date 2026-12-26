//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A constant `Some` of a reference is not `None`.

const STR: Option<&'static str> = Some("a");

fn main() {
    if let Some(_) = STR {
        assert!(false);
    }
}
