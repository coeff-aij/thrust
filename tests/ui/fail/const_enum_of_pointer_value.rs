//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The value behind the reference that a constant enum holds.

const PAIR: (i64, Option<&'static i64>) = (3, Some(&5));

fn main() {
    if let Some(x) = PAIR.1 {
        assert!(*x == 6);
    }
}
