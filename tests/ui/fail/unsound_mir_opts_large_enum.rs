//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -Z unsound-mir-opts
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `-Z unsound-mir-opts` is reset: the `EnumSizeOpt` pass it turns on would rewrite the copy of the
// large enum into a `Deinit` and a `copy_nonoverlapping`, on which Thrust panics.
enum Big {
    S(u8),
    L([u64; 64]),
}
fn store(b: Big, o: &mut Big) {
    *o = b;
}
fn main() {
    let mut o = Big::S(1);
    store(Big::S(2), &mut o);
    let r = match o {
        Big::S(x) => x,
        _ => 0,
    };
    assert!(r == 1);
}
