//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A slice iterator's predicate in `std.rs` reads the elements of the slice. Outside the length it
// reads a fixed value of the element type, which at these types holds one of the type parameter `U`:
// the query declares it, although only the definition of the predicate names it.

use thrust_models::Model;

#[derive(Clone, Copy)]
pub enum Tagged<U> {
    Keyed(U, usize),
    Plain(U),
}

impl<U: Model> Model for Tagged<U> {
    type Ty = Tagged<<U as Model>::Ty>;
}

fn walk_enums<U: Model + Copy>(v: &[Tagged<U>]) {
    for _x in v.iter() {}
}

fn walk_results<U: Model + Copy>(v: &[Result<(U, usize), U>]) {
    for _x in v.iter() {}
}

fn walk_arrays<U: Model + Copy>(v: &[[(U, usize); 2]]) {
    for _x in v.iter() {}
}

fn main() {
    let z = 0i64;
    walk_enums(&[Tagged::Plain(z)]);
    walk_results(&[Err(z)]);
    walk_arrays(&[[(z, 1), (z, 2)]]);
    assert!(z == 0);
}
