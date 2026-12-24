//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
use thrust_macros::{closure, ensures, law, predicate, requires};
use thrust_models::implies;
use thrust_models::{FnParam, Ghost};
use thrust_models::{exists, forall};
use thrust_models::model::{Closure, Mut};
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

// `find` as std's `Iterator::find` is implemented: a call of `try_fold`, whose closure `check`
// breaks with the first item the predicate accepts. `ControlFlow<B>` is std's `ControlFlow<B, ()>`.
// Deviations from std: `try_fold` is a free function with the `Try` type fixed to
// `ControlFlow<I::Item>`, and `check` is a closure written in `find` instead of a nested function
// returning `impl FnMut` (the frontend panics on the opaque type, `src/rty/subtyping.rs`).
// Both specifications relate the closure's states by `hist_inv!`, so each def is verified once over
// its type parameters (D34) and `main` uses `find`'s contract as instantiated. `check`'s
// `hist_inv` clause relates its states through the predicate it owns.

// Creusot's `common.rs`, the iterator specification every case shares: the trait predicates
// `produces(self, visited, o)`, `completed` and `invariant` (`true` unless the impl says otherwise),
// the laws `produces_refl` and `produces_trans` in Creusot's concatenation form, which every impl
// inherits and Thrust checks at each impl (Creusot restates them per impl with empty bodies), and
// `next` with Creusot's contract.
trait Iterator
where
    Self: Model,
    Self::Item: Model,
{
    type Item;

    #[predicate]
    fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool;

    #[predicate]
    fn completed(&mut self) -> bool;

    #[law]
    #[requires(Self::invariant(*a))]
    #[ensures(Self::produces(*a, Seq::empty(), *a))]
    fn produces_refl(a: &Self) {}

    #[law]
    #[requires(Self::produces(*a, ab, *b))]
    #[requires(Self::produces(*b, bc, *c))]
    #[ensures(Self::produces(*a, ab.concat(bc), *c))]
    fn produces_trans(a: &Self, ab: Seq<<Self::Item as Model>::Ty>, b: &Self, bc: Seq<<Self::Item as Model>::Ty>, c: &Self) {}

    #[predicate]
    fn invariant(self) -> bool {
        true
    }

    #[requires(Self::invariant(*self))]
    #[ensures(Self::invariant(!self))]
    #[ensures(result == None ==> Self::completed(self))]
    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, Seq::singleton(i), !self)))]
    fn next(&mut self) -> Option<Self::Item>;
}

#[derive(PartialEq)]
struct Range {
    start: isize,
    end: isize,
}

impl Model for Range {
    type Ty = Range;
}

impl Iterator for Range {
    type Item = isize;

    fn next(&mut self) -> Option<Self::Item> {
        if self.start < self.end {
            let item = self.start;
            self.start += 1;
            Some(item)
        } else {
            None
        }
    }



    #[predicate]
    fn completed(&mut self) -> bool {
        *self == !self && (*self).start >= (*self).end
    }

    #[predicate]
    fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool {
        self.end == o.end
        && self.start <= o.start
        && implies(visited.len() > 0, o.start <= o.end)
        && visited.len() == o.start - self.start
        && forall(|i: Int| implies(0 <= i && i < visited.len(), visited[i] == self.start + i))
    }
}

#[derive(PartialEq)]
enum ControlFlow<B> {
    Continue(()),
    Break(B),
}

impl<B: Model> Model for ControlFlow<B> {
    type Ty = ControlFlow<<B as Model>::Ty>;
}

impl<B> ControlFlow<B> {
    fn break_value(self) -> Option<B> {
        match self {
            ControlFlow::Continue(..) => None,
            ControlFlow::Break(x) => Some(x),
        }
    }
}

// std's default `try_fold` with the `Try` type fixed to `ControlFlow<I::Item>`: the closure may be
// called on every item in every state. `Continue` means `iter` produced some items and then
// completed; `Break(v)` means it produced some items and then `x`, on which a call of the closure
// from a state reachable from `f` returned `Break(v)`.
#[requires(I::invariant(*iter))]
#[requires(forall(|c: Closure<F>, x: <<I as Iterator>::Item as Model>::Ty|
    thrust_macros::pre!(c((), x))))]
#[ensures(I::invariant(!iter))]
#[ensures(
    (result == ControlFlow::Continue(())
        && exists(|s: Seq<<<I as Iterator>::Item as Model>::Ty>, mid: <I as Model>::Ty|
            I::produces(*iter, s, mid) && I::completed(Mut::new(mid, !iter))))
    || exists(|
        s: Seq<<<I as Iterator>::Item as Model>::Ty>,
        x: <<I as Iterator>::Item as Model>::Ty,
        v: <<I as Iterator>::Item as Model>::Ty
    |
        result == ControlFlow::Break(v)
        && I::produces(*iter, s.push(x), !iter)
        && exists(|c: Closure<F>, d: Closure<F>|
            thrust_macros::hist_inv!(f, c)
            && thrust_macros::post!(Mut::new(c, d)((), x), ControlFlow::Break(v))))
)]
fn try_fold<I, F>(iter: &mut I, init: (), f: F) -> ControlFlow<I::Item>
where
    I: Iterator + Model,
    F: FnMut((), I::Item) -> ControlFlow<I::Item>,
    <I as Iterator>::Item: Model,
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
    <<I as Iterator>::Item as Model>::Ty: Model<Ty = <<I as Iterator>::Item as Model>::Ty>,
{
    let it = iter;
    let mut g = f;
    I::produces_refl(it);
    // The items `it` produced so far.
    let mut gs = thrust_macros::ghost!(|| -> Seq<<<I as Iterator>::Item as Model>::Ty> {
        Seq::empty()
    });
    while let Some(x) = it.next() {
        thrust_macros::invariant!(|
            it: &mut I,
            g: F,
            gs: Ghost<Seq<<<I as Iterator>::Item as Model>::Ty>>,
            f: FnParam<F>,
            iter: FnParam<&mut I>
        |
            !it == !iter.at_entry()
            && I::invariant(*it)
            && I::produces(*iter.at_entry(), gs, *it)
            && thrust_macros::hist_inv!(f.at_entry(), g)
            && forall(|c: Closure<F>, x: <<I as Iterator>::Item as Model>::Ty|
                thrust_macros::pre!(c((), x))));
        let gx = thrust_macros::ghost!(|x: <I as Iterator>::Item| -> <I as Iterator>::Item { x });
        match g(init, x) {
            ControlFlow::Continue(()) => {}
            ControlFlow::Break(b) => return ControlFlow::Break(b),
        }
        gs = thrust_macros::ghost!(|
            gs: Ghost<Seq<<<I as Iterator>::Item as Model>::Ty>>,
            gx: Ghost<<I as Iterator>::Item>
        | -> Seq<<<I as Iterator>::Item as Model>::Ty> { gs.push(gx) });
    }
    ControlFlow::Continue(())
}

// std's `find`, with a weaker specification than std.rs's `Iterator::find`: `None` means `iter`
// produced some items and then completed; `Some(v)` means it produced some items and then `v`,
// which the predicate accepted in a state reachable from `predicate`. That it rejected the items
// before `v`, which std.rs states, is not stated here.
#[requires(I::invariant(*iter))]
#[requires(forall(|c: Closure<P>, x: <<I as Iterator>::Item as Model>::Ty|
    thrust_macros::pre!(c(x))))]
#[ensures(I::invariant(!iter))]
#[ensures(
    (result == None
        && exists(|s: Seq<<<I as Iterator>::Item as Model>::Ty>, mid: <I as Model>::Ty|
            I::produces(*iter, s, mid) && I::completed(Mut::new(mid, !iter))))
    || exists(|
        s: Seq<<<I as Iterator>::Item as Model>::Ty>,
        v: <<I as Iterator>::Item as Model>::Ty
    |
        result == Some(v)
        && I::produces(*iter, s.push(v), !iter)
        && exists(|c: Closure<P>, d: Closure<P>|
            thrust_macros::hist_inv!(predicate, c)
            && thrust_macros::post!(Mut::new(c, d)(v), false)))
)]
fn find<I, P>(iter: &mut I, mut predicate: P) -> Option<I::Item>
where
    I: Iterator + Model,
    P: FnMut(&I::Item) -> bool,
    <I as Iterator>::Item: Model,
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
    <<I as Iterator>::Item as Model>::Ty: Model<Ty = <<I as Iterator>::Item as Model>::Ty>,
{
    // `check` owns the predicate, so its states are related as the predicate's are.
    let check = closure!(
        captures(predicate: &mut P),
        hist_inv(thrust_macros::hist_inv!(*predicate, !predicate)),
        move |(): (), x: I::Item| -> ControlFlow<I::Item> {
            if predicate(&x) { ControlFlow::Break(x) } else { ControlFlow::Continue(()) }
        },
    );
    try_fold(iter, (), check).break_value()
}

fn main() {
    let c = closure!(
        requires(true),
        ensures(result == (*x >= 5)),
        |x: &isize| -> bool { *x >= 5 },
    );
    let mut it = Range { start: 0, end: 10 };
    let r = find(&mut it, c);
    assert!(match r { Some(v) => v >= 5, None => true });
}
