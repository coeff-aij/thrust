//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A macro declares a `use` in the host that makes `f` another function, for the block in place and
// for the copy nested in the host alike, so the contract written for the module's `f` does not
// hold.
mod other {
    pub fn f(a: i64) -> i64 {
        a + 1
    }
}
fn f(a: i64) -> i64 {
    a + 2
}
macro_rules! use_other {
    () => {
        use other::f;
    };
}

#[thrust_macros::context]
fn host(x: i64) -> i64 {
    use_other!();
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == x + 2)]
    thrust_macros::block_contract!(|x: i64| -> i64 { f(x) })
}

fn main() {
    let _ = host(0);
}
