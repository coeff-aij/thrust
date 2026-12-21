//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `for` loop whose body always returns never reaches its head again, so it is no loop in the
// MIR and its iterator history has no head to hold at.
fn first_or_zero(n: i64) -> i64 {
    for i in 0..n {
        return i;
    }
    0
}

fn always_panics(n: i64) {
    for _ in 0..n {
        panic!("never reaches the next item");
    }
}

fn main() {
    assert!(first_or_zero(0) == 0);
    always_panics(0);
}
