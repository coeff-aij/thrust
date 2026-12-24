//@compile-flags: -C debug-assertions=off
// `foo` is a copy of the listed `f`: after MIR copy propagation the body would seem to use `f`,
// but the copy of the block names the host's local `foo`, which it cannot capture.
fn foo(a: i64) -> i64 {
    a + 10
}

fn host<F: Fn(i64) -> i64 + Copy>(f: F) -> i64 {
    let foo = f;
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(true)]
    thrust_macros::block_contract!(|f: F| -> i64 { foo(1) //~ ERROR: can't capture dynamic environment in a fn item
    })
}

fn main() {}
