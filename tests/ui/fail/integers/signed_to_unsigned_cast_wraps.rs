//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The cast of a negative `i64` to `u64` wraps into the unsigned range: it is neither negative nor
// the unwrapped value, so it is not below 5.
fn main() {
    let x: i64 = -1;
    assert!((x as u64) < 5);
}
