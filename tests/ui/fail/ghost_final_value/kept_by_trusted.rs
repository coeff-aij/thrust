//@no-rustfix
//@compile-flags: -C debug-assertions=off
// `tie` names no type that holds itself, and the impl's functions that make the ghosts are trusted:
// their contracts are true, and their signatures say what the ghosts keep.
use thrust_macros::{context, ensures, ghost, law, logic, requires};
use thrust_models::model::Mut;
use thrust_models::{Ghost, Model};

#[derive(PartialEq)]
enum List {
    Nil,
    Cons(Mut<List>),
}

impl Model for List {
    type Ty = Self;
}

trait Keep: Model<Ty = Self> + Sized {
    #[logic]
    fn keep(r: Mut<Self>) -> Self;

    #[law]
    #[ensures(Self::keep(*r) != !(*r))]
    fn keep_grows(r: &Mut<Self>);

    #[ensures(true)]
    fn nothing() -> Ghost<Self>;

    #[ensures(result == Self::keep(*r))]
    fn kept(r: &Ghost<Mut<Self>>) -> Ghost<Self>;
}

impl Keep for List {
    #[logic]
    fn keep(r: Mut<List>) -> List {
        List::Cons(r)
    }

    fn keep_grows(r: &Mut<List>) {}

    #[thrust::trusted]
    #[requires(true)]
    #[ensures(true)]
    fn nothing() -> Ghost<List> { //~ ERROR: may keep a value whose type holds itself through a `&mut`
        unimplemented!()
    }

    #[thrust::trusted]
    #[requires(true)]
    #[ensures(result == List::keep(*r))]
    fn kept(r: &Ghost<Mut<List>>) -> Ghost<List> {
        unimplemented!()
    }
}

#[context]
#[requires(true)]
#[ensures(true)]
fn tie<T: Keep>() {
    let mut g: Ghost<T> = T::nothing();
    let r = &mut g;
    let kept = ghost!(|r: &mut Ghost<T>| -> Mut<T> { r });
    *r = T::kept(&kept);
    assert!(false);
}

fn main() {
    tie::<List>();
}
