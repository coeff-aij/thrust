//@compile-flags: -C debug-assertions=off

// `next` of an `IteratorSpec` type with a contract of its own while std.rs gives `Iterator::next` one:
// write the contract on one of them; what depends on the impl goes into `IteratorSpec`'s predicates
// (`pass/iterators/local_iterator_spec_own_contract.rs`).
use thrust_macros::predicate;
use thrust_models::{forall, Model, model::{Int, Seq}};
struct Counter {
    cur: i64,
    end: i64,
}

// `(*self).0` is `self.cur`, `(*self).1` is `self.end`.
impl Model for Counter {
    type Ty = (Int, Int);
}

impl Iterator for Counter {
    type Item = i64;

    #[thrust_macros::ensures(
        ((*self).0 < (*self).1
            && result == Some((*self).0)
            && (!self).0 == (*self).0 + 1
            && (!self).1 == (*self).1)
        || ((*self).0 >= (*self).1 && result == None && !self == *self)
    )]
    fn next(&mut self) -> Option<i64> { //~ ERROR: has a contract of its own
        if self.cur < self.end {
            let x = self.cur;
            self.cur += 1;
            Some(x)
        } else {
            None
        }
    }
}

impl IteratorSpec for Counter {
    #[predicate]
    fn inv(self) -> bool {
        self.0 <= self.1
    }

    #[predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        self.1 == o.1
        && self.0 <= o.0 && o.0 <= o.1
        && visited.len() == o.0 - self.0
        && forall(|i: Int| !(0 <= i && i < visited.len()) || visited[i] == self.0 + i)
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        *self == !self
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

fn main() {
    let mut c = Counter { cur: 0, end: 3 };
    let x = c.next();
    assert!(matches!(x, Some(0)));
}
