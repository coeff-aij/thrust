//@no-rustfix
//@compile-flags: -C debug-assertions=off
// `post!` says what the contract says, here of a final value: `r` would end as `true` exactly if it
// does not.
use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

#[requires(true)]
#[ensures(!a == true)]
fn set(a: &mut Ghost<bool>) {
    *a = ghost!(true);
}

fn main() {
    let mut g: Ghost<bool> = ghost!(false);
    let r = &mut g;
    *r = ghost!(|r: &mut Ghost<bool>| -> bool { !thrust_macros::post!(set(r), ()) }); //~ ERROR: this `ghost!` reads the final value of a `&mut`
    assert!(false);
}
