//@no-rustfix
//@compile-flags: -C debug-assertions=off
// `tie` names no type that holds itself: only the impl says that `T::Kept` may be a `List`.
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

trait Keep: Sized {
    type Kept: Model<Ty = Self::Kept>;

    #[logic]
    fn nothing() -> Self::Kept;

    #[logic]
    fn keep(r: Mut<Self::Kept>) -> Self::Kept;

    #[law]
    #[ensures(Self::keep(*r) != !(*r))]
    fn keep_grows(r: &Mut<Self::Kept>);
}

#[derive(PartialEq)]
struct Lists;

impl Model for Lists {
    type Ty = Self;
}

impl Keep for Lists {
    type Kept = List;

    #[logic]
    fn nothing() -> List {
        List::Nil
    }

    #[logic]
    fn keep(r: Mut<List>) -> List {
        List::Cons(r)
    }

    fn keep_grows(r: &Mut<List>) {}
}

#[context]
#[requires(true)]
#[ensures(true)]
fn tie<T: Keep>() {
    let mut g: Ghost<T::Kept> = ghost!(|| -> T::Kept { T::nothing() }); //~ ERROR: may keep a value whose type holds itself through a `&mut`
    let r = &mut g;
    *r = ghost!(|r: &mut Ghost<T::Kept>| -> T::Kept { T::keep(r) });
    assert!(false);
}

fn main() {
    tie::<Lists>();
}
