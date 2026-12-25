//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The ghost beside the `&mut` in the payload keeps the whole borrow, with its final value.

use thrust_models::Ghost;

enum Wrap<T> {
    Of(T),
}

fn main() {
    let mut a = 1_i64;
    {
        let target = &mut a;
        let kept: Ghost<&mut i64> = ghost!(target);
        let wrap = Wrap::Of((target, kept));
        let Wrap::Of((payload, _kept)) = wrap;
        *payload = 5;
    }
    assert!(a == 0);
}
