//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A closure defined and called in a block's body: its result is what the closure computes.
fn main() {
    let n = 5i64;
    let r =
        #[thrust_macros::requires(0 < n && n < 100)]
        #[thrust_macros::ensures(result == n + 2)]
        thrust_macros::block_contract!(|n: i64| -> i64 {
            let add = |m: i64| m + 1;
            add(n)
        });
    assert!(r == 7);
}
