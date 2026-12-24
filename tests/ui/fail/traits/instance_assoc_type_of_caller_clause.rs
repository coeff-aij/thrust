//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The type parameter of `caller` has the name and the index of that of `pass`, but only the
// where-clause of `caller` says that `T::Assoc` is a `&mut`.
trait Tr {
    type Assoc;
}

fn pass<T: Tr>(x: T::Assoc) -> T::Assoc {
    let held = (x, 1);
    held.0
}

#[thrust_macros::requires(*p == 0)]
#[thrust_macros::ensures(result == 0)] // it is 5
fn caller<T: Tr<Assoc = &'static mut i64>>(p: &'static mut i64, _t: &T) -> i64 {
    let q = pass::<T>(p);
    *q = 5;
    let read = *q;
    read
}

fn main() {}
