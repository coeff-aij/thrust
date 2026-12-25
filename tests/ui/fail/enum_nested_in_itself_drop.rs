//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// An enum inside itself at other arguments is not recursive: its drop resolves the inner reference.
fn main() {
    let mut n = 1;
    let _ = Some(Box::new(Some(&mut n)));
    assert!(n == 2);
}
