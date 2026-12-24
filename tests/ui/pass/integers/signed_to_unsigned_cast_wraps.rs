//@check-pass
//@compile-flags: -C debug-assertions=off

// A negative signed value cast to an unsigned type wraps into its range, as the Rust Reference
// says: `-1i64 as u64` is `2^64 - 1` and `-1i64 as u8` is `255`.
fn main() {
    let x: i64 = -1;
    assert!(x as u64 == 18446744073709551615);
    assert!(x as u8 == 255);
}
