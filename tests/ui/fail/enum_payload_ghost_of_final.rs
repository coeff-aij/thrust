//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The ghost beside the `&mut` in the payload holds its final value.

use thrust_models::Ghost;

enum Wrap<T> {
    Of(T),
}

fn main() {
    let mut a = 1_i64;
    {
        let target = &mut a;
        let last: Ghost<i64> = ghost!(!target);
        let wrap = Wrap::Of((target, last));
        let Wrap::Of((payload, _last)) = wrap;
        *payload = 5;
    }
    assert!(a == 0);
}
