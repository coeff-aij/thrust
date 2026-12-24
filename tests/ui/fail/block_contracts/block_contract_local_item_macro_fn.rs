//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A macro declares a local `fn g` in the host, which shadows the module's `g` for the block in
// place and for the copy nested in the host alike, so the contract written for the module's `g`
// does not hold.
fn g(a: i64) -> i64 {
    a + 2
}
macro_rules! local_g {
    () => {
        fn g(a: i64) -> i64 {
            a + 1
        }
    };
}

#[thrust_macros::context]
fn host(x: i64) -> i64 {
    local_g!();
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == x + 2)]
    thrust_macros::block_contract!(|x: i64| -> i64 { g(x) })
}

fn main() {
    let _ = host(0);
}
