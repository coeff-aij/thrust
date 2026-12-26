//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The payload is a `&mut`, whose final value is that of the reborrow `payload` once `wrap` is
// moved out of.

enum Wrap<T> {
    Of(T),
}

fn main() {
    let mut a = 1_i64;
    {
        let wrap = Wrap::Of(&mut a);
        let Wrap::Of(payload) = wrap;
        *payload = 5;
    }
    assert!(a == 0);
}
