//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

// A ghost of a `&mut` in an enum inside itself, at other arguments and through another enum:
// dropping the outer enum does not resolve the ghost.
// Fail twin: the value the ghosts keep would be the final one.

use thrust_macros::ghost;
use thrust_models::Ghost;

enum List<'a> {
    Nil,
    Cons(Ghost<&'a mut i64>, &'a mut i64, Option<Box<List<'a>>>),
}

fn main() {
    let mut m: i64 = 1;
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    let h: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    *p = 5;
    let _ = Some(Box::new(Some(g)));
    let _ = List::Cons(h, &mut m, Some(Box::new(List::Nil)));
    assert!(n == 7);
    assert!(m == 1);
}
