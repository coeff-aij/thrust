//@no-rustfix
//@compile-flags: -C debug-assertions=off
// The trait has no impl to read, but the signature of its item names a `&mut`.
use thrust_macros::{context, ensures, ghost, law, logic, requires};
use thrust_models::model::{Int, Mut};
use thrust_models::Ghost;

trait Next {
    #[logic]
    fn next(r: Mut<Int>) -> Int;

    #[law]
    #[ensures(Self::next(*r) == !(*r) + 1)]
    fn next_of_final(r: &Mut<Int>);
}

#[context]
#[requires(true)]
#[ensures(true)]
fn tie<T: Next>() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    *r = ghost!(|r: &mut Ghost<Int>| -> Int { T::next(r) }); //~ ERROR: this `ghost!` reads the final value of a `&mut`
    assert!(false);
}

fn main() {}
