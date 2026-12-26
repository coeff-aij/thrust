//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `next` of the generic impl has its own contract, and only `Empty<i64>` implements `IteratorSpec`,
// so std.rs's contract of `next` applies there. A `post!` over any `A` would mean the impl's
// contract in `none`, which has no result `Some(5)`, and std.rs's, which allows it, at `Empty<i64>`.

use thrust_macros::{ensures, post, predicate, requires};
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
        true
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

#[requires(post!(<Empty<A> as Iterator>::next(it), Some(r)))] //~ ERROR: covers only at some type arguments
#[ensures(false)]
fn none<A: Model>(it: &mut Empty<A>, r: i64) {}

fn main() {
    let mut it = Empty::<i64> { n: 0, a: 0 };
    none(&mut it, 5);
    assert!(false);
}
