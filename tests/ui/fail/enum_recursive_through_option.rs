//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

// The drop of an enum that holds itself through another enum resolves the reference of its first
// node.
enum List<'a> {
    Nil,
    Cons(&'a mut i64, Option<Box<List<'a>>>),
}

fn main() {
    let mut n = 1;
    let _ = List::Cons(&mut n, Some(Box::new(List::Nil)));
    assert!(n == 2);
}
