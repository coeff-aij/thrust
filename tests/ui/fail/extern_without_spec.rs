//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A function of another crate without a specification (`std::process::id`) may be called on a
// path that ends in a call that does not return only where the call is unreachable.
fn f(x: i64) -> i64 {
    if x < 0 {
        let _ = std::process::id();
        unreachable!();
    }
    x
}

fn main() {
    let _ = f(-1);
}
