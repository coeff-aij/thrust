//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `Up`'s `sum` has a spec of its own at `S = usize`, an extern spec. `sum_all`, verified once over
// `I`, takes std.rs's `sum` contract at `usize`; at `I = Up` the call runs the override, whose own
// spec must refine that contract there.
use thrust_models::{exists, forall, Model, model::{Int, Mut, Seq}};
#[derive(PartialEq)]
struct Up {
    n: usize,
}

impl Model for Up {
    type Ty = Up;
}

impl Iterator for Up {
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
        S::sum(self)
    }
}

#[thrust_macros::context]
impl IteratorSpec for Up {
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

#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::inv(it))]
#[thrust_macros::ensures(
    exists(|prod: Seq<<usize as Model>::Ty>,
                           done: <I as Model>::Ty,
                           fin: <I as Model>::Ty|
        I::produces(it, prod, done)
            && I::completed(Mut::new(done, fin))
            && result == seq_sum(prod, prod.len()))
)]
fn _extern_spec_usize_sum<I>(it: I) -> usize
where
    I: IteratorSpec<Item = usize>,
{
    <usize as std::iter::Sum<usize>>::sum(it)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(it.n <= 3)]
#[thrust_macros::ensures(
    exists(|prod: Seq<<usize as Model>::Ty>, done: Up, fin: Up|
        <Up as IteratorSpec>::produces(it, prod, done)
            && <Up as IteratorSpec>::completed(Mut::new(done, fin))
            && result == seq_sum(prod, prod.len()))
)]
fn _extern_spec_up_sum(it: Up) -> usize {
    <Up as Iterator>::sum::<usize>(it)
}

#[thrust_macros::requires(I::inv(it))]
#[thrust_macros::ensures(
    exists(|prod: Seq<<usize as Model>::Ty>, done: <I as Model>::Ty, fin: <I as Model>::Ty|
        I::produces(it, prod, done)
            && I::fold_completed(Mut::new(done, fin))
            && result == seq_sum(prod, prod.len()))
)]
fn sum_all<I: IteratorSpec<Item = usize>>(it: I) -> usize {
    it.sum()
}

fn main() {
    let s = sum_all(Up { n: 0 });
    assert!(s == 3);
}
