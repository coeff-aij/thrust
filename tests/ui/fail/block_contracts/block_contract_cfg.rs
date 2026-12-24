//@compile-flags: -C debug-assertions=off
// A `#[cfg(..)]` on a `block_contract!` call is an error that says where to put it.
fn main() {
    let n = 1;
    #[cfg(any())] //~ ERROR: a `block_contract!` call cannot be configured out
    thrust_macros::block_contract!(|n: i64| {
        let _ = n;
    });
}
