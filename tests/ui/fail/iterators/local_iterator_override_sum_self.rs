//@error-in-other-file: cannot be checked against that spec
//@compile-flags: -C debug-assertions=off

// `W<P>`'s `sum`, verified once over `P` and `S`, calls itself at `S = usize`, where it takes
// std.rs's `sum` contract; its body would have to be checked against that contract inside its own
// analysis, so Thrust stops.
use thrust_models::{forall, Model, model::{Int, Seq}};
#[derive(PartialEq)]
struct W<P: Model> {
    n: usize,
    p: std::marker::PhantomData<P>,
}

impl<P: Model> Model for W<P> {
    type Ty = W<P>;
}

impl<P: Model> Iterator for W<P> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.n < 3 {
            let x = self.n;
            self.n += 1;
            Some(x)
        } else {
            None
        }
    }

    fn sum<S: std::iter::Sum<usize>>(self) -> S {
        if self.n == 1 {
            let s: usize = W::<P> { n: 0, p: std::marker::PhantomData }.sum();
            assert!(s == 3);
        }
        S::sum(W::<P> { n: 3, p: std::marker::PhantomData })
    }
}

#[thrust_macros::context]
impl<P: Model> IteratorSpec for W<P> {
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        self.n <= 3
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<usize>, o: Self) -> bool {
        self.n <= o.n
            && o.n <= 3
            && visited.len() == o.n - self.n
            && forall(|i: Int| {
                !(0 <= i && i < visited.len()) || visited[i] == self.n + i
            })
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        (*self).n >= 3 && *self == !self
    }

    fn produces_refl(a: &Self) {}
    fn produces_trans(
        a: &Self,
        ab: Seq<<usize as Model>::Ty>,
        b: &Self,
        bc: Seq<<usize as Model>::Ty>,
        c: &Self,
    ) {
    }
}

struct Mine;

impl std::iter::Sum<usize> for Mine {
    fn sum<I: Iterator<Item = usize>>(_: I) -> Mine {
        Mine
    }
}

fn main() {
    let _m: Mine = W::<i64> { n: 1, p: std::marker::PhantomData }.sum();
}
