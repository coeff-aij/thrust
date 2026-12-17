//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -A unused-variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `std.rs` specifies `Iterator::sum` at `usize` only. A caller generic in the sum's type takes
// the method as unspecified, so it is callable; at `usize` the spec gives 0 + 1 + 2.
fn total<I: Iterator<Item = usize>, S: std::iter::Sum<usize>>(it: I) -> S {
    it.sum::<S>()
}

fn main() {
    let r: usize = total(0..3usize);
    assert!(r == 4);
}
