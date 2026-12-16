//@compile-flags: -Adead_code -C debug-assertions=off

// A variable a quantifier binds ranges over its type's values, but inside an enum that recurs in
// its own payload the facts of an unsigned field cannot be stated: such a variable is rejected,
// so that assuming a statement true of every value assumes nothing false.
use thrust_models::forall;

enum List {
    Nil,
    Cons(u64, Box<List>),
}

fn main() {
    let x = 0i64;
    thrust_macros::assume!(|x: i64| x == 0 && forall(|l: List| match l {
        //~^ ERROR: cannot all be stated
        List::Cons(_, t) => match *t {
            List::Cons(n, _) => n >= 0,
            List::Nil => true,
        },
        List::Nil => true,
    }));
    assert!(x == 1);
}
