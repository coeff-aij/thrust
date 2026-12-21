//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A tuple parameter holding a `&mut` is passed as a call passes it, so the write through it is
// in the call's effect: `a == 0` does not follow.
fn main() {
    let mut a = 0i64;
    {
        let t = (&mut a, 0i64);
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(true)]
        thrust_macros::block_contract!(|t: (&mut i64, i64)| -> () { *t.0 = 5; });
    }
    assert!(a == 0);
}
