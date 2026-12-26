//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The refinement inferred for `T` is assumed of the final value of `payload` from the borrow on, so
// it may not name that value: the write would be checked under an assumption about what it stores.

enum Wrap<T> {
    Of(T),
}

fn main() {
    let mut wrap = Wrap::Of(1_i64);
    let Wrap::Of(ref mut payload) = wrap;
    *payload = 5;
    let Wrap::Of(value) = wrap;
    assert!(value == 0);
}
