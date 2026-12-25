//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// No ghost may keep a `List`, as Thrust's own of a `for` loop would: the loop is checked without
// them.
use thrust_macros::{context, ensures, requires};
use thrust_models::Model;

enum List<'a> {
    Nil,
    Cons(u8, &'a mut List<'a>),
}

impl<'a> Model for List<'a> {
    type Ty = Self;
}

#[context]
#[requires(true)]
#[ensures(result > 0)]
fn count<'a>(lists: &mut Vec<List<'a>>) -> i64 {
    let mut n = 0;
    for list in lists.iter_mut() {
        *list = List::Nil;
        n += 1;
    }
    n
}

fn main() {}
