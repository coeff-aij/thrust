//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@error-in-other-file: invalid datatype declaration, unknown sort
// `Node<T>` holds itself through a `&mut` only where the caller has `T::Next = Node<T>`, which no
// ghost's type shows. Thrust does not support an enum with a field of an associated type, so the
// query is ill-formed and nothing is proved. Once it is supported, `tie` has to be refused.
use thrust_macros::{context, ensures, ghost, logic, requires};
use thrust_models::model::Mut;
use thrust_models::{forall, Ghost, Model};

trait Link: Sized {
    type Next: Model<Ty = Self::Next>;
}

enum Node<T: Link> {
    Nil,
    Cons(Mut<T::Next>),
}

impl<T: Link> PartialEq for Node<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Link> Model for Node<T> {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Closed;

impl Model for Closed {
    type Ty = Self;
}

impl Link for Closed {
    type Next = Node<Closed>;
}

trait Same<B: Model>: Model<Ty = Self> + Sized {
    #[logic]
    fn same(self) -> B;
}

impl<B: Model<Ty = B>> Same<B> for B {
    #[logic]
    fn same(self) -> B {
        self
    }
}

#[context]
#[requires(forall(|r: Mut<T::Next>| <Node<T> as Same<T::Next>>::same(Node::Cons(r)) != !r))]
#[ensures(true)]
fn tie<T: Link>()
where
    Node<T>: Same<T::Next>,
{
    let mut g: Ghost<T::Next> =
        ghost!(|| -> T::Next { <Node<T> as Same<T::Next>>::same(Node::Nil) });
    let r = &mut g;
    *r = ghost!(|r: &mut Ghost<T::Next>| -> T::Next {
        <Node<T> as Same<T::Next>>::same(Node::Cons(r))
    });
    assert!(false);
}

fn main() {
    tie::<Closed>();
}
