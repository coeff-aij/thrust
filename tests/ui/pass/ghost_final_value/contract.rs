//@check-pass
//@compile-flags: -C debug-assertions=off
// `post!` in a ghost term, of a contract whose values hold no `&mut`.
use thrust_macros::{ensures, ghost, proof_assert, requires};
use thrust_models::Ghost;

#[requires(true)]
#[ensures(result == x + 1)]
fn succ(x: i64) -> i64 {
    x + 1
}

fn main() {
    let y = 3i64;
    let mut g: Ghost<bool> = ghost!(false);
    let r = &mut g;
    *r = ghost!(|y: i64| -> bool { thrust_macros::post!(succ(y), 4) });
    proof_assert!(|g: Ghost<bool>| g == true);
}
