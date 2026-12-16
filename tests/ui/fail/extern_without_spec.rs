//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A function of another crate without a specification (`std::process::id`), called on a path that
// ends in a call that does not return, does not stop the analysis; the path must be unreachable,
// and here it is reached. The verdict cannot tell the call from the panic after it, since both are
// on that path: the pass twin shows that the call is accepted where the path is unreachable.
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
