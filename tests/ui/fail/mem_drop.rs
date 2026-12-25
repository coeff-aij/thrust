//@error-in-other-file: Unsat
//@compile-flags: -Adropping_references -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `drop(x)` ends the `&mut`s in `x` and runs its destructor, as the end of a scope does.

struct SetOnDrop<'a>(&'a mut i32);

impl Drop for SetOnDrop<'_> {
    fn drop(&mut self) {
        *self.0 = 7;
    }
}

fn drop_generic<T>(x: T) {
    drop(x)
}

fn main() {
    let mut a = 0;
    let r = &mut a;
    *r = 3;
    drop(r);
    assert!(a == 3);

    let guard = SetOnDrop(&mut a);
    drop(guard);
    assert!(a == 3);

    let r = &mut a;
    *r += 1;
    drop_generic(r);
    assert!(a == 8);
}
