//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The cast of `-1i64` to `u8` is 255, not any other value.
fn main() {
    let x: i64 = -1;
    assert!(x as u8 != 255);
}
