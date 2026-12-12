//@compile-flags: -C debug-assertions=off

// The orphan rule lets a crate implement `IteratorSpec` for `Box<Once>`, but the `Iterator` impl
// that runs there is std's `Box<I>` impl, which Thrust does not check against std.rs's `next`
// contract, so this impl would let the assertion below verify, though `next` returns `Some(1)`.
use thrust_models::{Model, model::{Int, Seq}};

struct Once(bool);

impl Model for Once {
    type Ty = (bool,);
}

impl Iterator for Once {
    type Item = i64;

    fn next(&mut self) -> Option<i64> {
        if self.0 {
            self.0 = false;
            Some(1)
        } else {
            None
        }
    }
}

#[thrust_macros::context]
impl IteratorSpec for Box<Once> {
//~^ ERROR: is implemented only where the crate implements the std trait it extends
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        true
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        visited.len() == 0
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        true
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(a: &Self, ab: Seq<Int>, b: &Self, bc: Seq<Int>, c: &Self) {}
}

fn main() {
    let mut b = Box::new(Once(true));
    assert!(b.next().is_none());
}
