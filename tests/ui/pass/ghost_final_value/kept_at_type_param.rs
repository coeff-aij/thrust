//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A ghost of an associated type keeps a borrow, which no impl in the crate makes part of a type
// that holds itself.
use thrust_macros::{context, ensures, ghost, law, logic, proof_assert, requires};
use thrust_models::model::{Int, Mut};
use thrust_models::{Ghost, Model};

#[derive(PartialEq)]
enum Slot {
    Empty,
    Full(Mut<Int>),
}

impl Model for Slot {
    type Ty = Self;
}

trait Keep: Sized {
    type Kept: Model<Ty = Self::Kept>;

    #[logic]
    fn keep(r: Mut<Int>) -> Self::Kept;

    #[logic]
    fn last(kept: Self::Kept) -> Int;

    #[law]
    #[ensures(Self::last(Self::keep(*r)) == !(*r))]
    fn last_kept(r: &Mut<Int>);
}

#[derive(PartialEq)]
struct Slots;

impl Model for Slots {
    type Ty = Self;
}

impl Keep for Slots {
    type Kept = Slot;

    #[logic]
    fn keep(r: Mut<Int>) -> Slot {
        Slot::Full(r)
    }

    #[logic]
    fn last(kept: Slot) -> Int {
        match kept {
            Slot::Full(r) => !r,
            Slot::Empty => 0,
        }
    }

    fn last_kept(r: &Mut<Int>) {}
}

#[context]
#[requires(true)]
#[ensures(true)]
fn keeps<T: Keep>() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    let kept: Ghost<T::Kept> = ghost!(|r: &mut Ghost<Int>| -> T::Kept { T::keep(r) });
    *r = ghost!(1);
    proof_assert!(|kept: Ghost<T::Kept>| T::last(kept) == 1);
}

fn main() {
    keeps::<Slots>();
}
