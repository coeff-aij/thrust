//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The array of a ghost value's type may be the associated type in the payload of an enum.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{model::Seq, Ghost, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    fn all_good(x: Self) {}
}

trait Has {
    type Elem: Good;
}

struct Pairs;

impl Model for Pairs {
    type Ty = Pairs;
}

impl Has for Pairs {
    type Elem = [i64; 2];
}

enum Node<H: Has> {
    Leaf(H::Elem),
    Empty(H),
}

impl<H: Has> Model for Node<H> {
    type Ty = Option<<H::Elem as Model>::Ty>;
}

#[context]
#[requires(true)]
#[ensures(match s {
    Some(p) => <H::Elem as Good>::good(p),
    None => true,
})]
fn all<H: Has>(s: Ghost<Node<H>>) {}

fn main() {
    let z = 0i64;
    let g: Ghost<Node<Pairs>> = ghost!(|z: i64| -> Node<Pairs> {
        Some(Seq::singleton(z).concat(Seq::singleton(z)))
    });
    all::<Pairs>(g);
    assert!(z == 0);
}
