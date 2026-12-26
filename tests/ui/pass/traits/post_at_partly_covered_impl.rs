//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `next` of the generic impl has its own contract, and only `Empty<i64>` implements `IteratorSpec`,
// so std.rs's contract of `next` applies there. `post!` in a function over `A` reads std.rs's
// contract where the function is bounded by `Empty<A>: IteratorSpec`.

use thrust_macros::{ensures, post, pre, predicate, requires};
use thrust_models::{
    model::{Int, Seq},
    Model,
};

struct Empty<A> {
    n: i64,
    a: A,
}

impl<A: Model> Model for Empty<A> {
    type Ty = (Int, A::Ty);
}

#[thrust_macros::context]
impl<A: Model> Iterator for Empty<A> {
    type Item = i64;

    #[requires(true)]
    #[ensures(result == None)]
    fn next(&mut self) -> Option<i64> {
        None
    }
}

impl IteratorSpec for Empty<i64> {
    #[predicate]
    fn inv(self) -> bool {
        true
    }

    #[predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        visited.len() == 0
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        true
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: Seq<<Self::Item as Model>::Ty>,
        b: &Self,
        bc: Seq<<Self::Item as Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[requires(pre!(<Empty<A> as Iterator>::next(it)))]
#[ensures(post!(<Empty<A> as Iterator>::next(it), result))]
fn step<A: Model>(it: &mut Empty<A>) -> Option<i64>
where
    Empty<A>: IteratorSpec + Iterator<Item = i64>,
{
    it.next()
}

fn main() {
    let mut it = Empty::<i64> { n: 0, a: 0 };
    assert!(step(&mut it).is_none());
}
