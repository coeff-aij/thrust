//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int};

// The elements of the result as Creusot's contract of `Vec::insert` lists them.
#[requires(index <= (*v).len())]
#[ensures((!v).len() == (*v).len() + 1 && (!v)[index] == x)]
#[ensures(forall(|i: Int| (0 <= i && i < index) ==> (!v)[i] == (*v)[i]))]
#[ensures(forall(|i: Int| (index <= i && i < (!v).len()) ==> (!v)[i] == (*v)[i - 1]))]
fn insert_at(v: &mut Vec<u32>, index: usize, x: u32) {
    v.insert(index, x);
}

fn main() {
    let mut v = Vec::new();
    v.push(1);
    v.push(3);
    insert_at(&mut v, 1, 2);
    assert!(v.len() == 3 && v[0] == 1 && v[1] == 2 && v[2] == 3);
}
