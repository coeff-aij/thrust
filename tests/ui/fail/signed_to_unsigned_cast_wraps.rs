//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The cast of a negative signed value to an unsigned type is in the unsigned range: it is neither
// negative nor the unwrapped value.
fn main() {
    let x: i64 = -1;
    assert!(x as u64 == 0 || (x as u64) < 5);
    assert!(x as u8 != 255);
}
