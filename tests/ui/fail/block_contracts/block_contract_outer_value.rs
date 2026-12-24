//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A trusted block whose value is the outer variable its body returns (`{ x }`): the code after it
// knows of the value what `ensures` says, as after a call, and not that it is `x`: `r == x` does
// not follow.
#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn main() {
    let x = rand();
    let r = #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result > 0)]
    thrust_macros::block_contract!(|x: i64| -> i64 { x });
    assert!(r == x);
}
