//@compile-flags: -C debug-assertions=off
// A closure the body calls shadows a function of the module: the copy of the block names the
// host's local `foo` too, which it cannot capture.
fn foo(a: i64) -> i64 {
    a + 10
}

#[thrust_macros::context]
#[thrust_macros::ensures(result == 11)]
fn host() -> i64 {
    let foo = |a: i64| a + 1;
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 11)]
    thrust_macros::block_contract!(|| -> i64 { foo(1) //~ ERROR: can't capture dynamic environment in a fn item
    })
}

fn main() {
    assert!(host() == 11);
}
