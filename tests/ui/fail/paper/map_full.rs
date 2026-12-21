//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The pass test of the same name with `Map::invariant` without `next_precondition`, so nothing gives
// the closure's precondition at its call.
use thrust_models::implies;
use thrust_macros::{ensures, hist_inv, law, post, pre, predicate, requires};
use thrust_models::model::{Closure, Int, Mut, Seq};
use thrust_models::{exists, forall, Model};

#[derive(PartialEq)]
struct Range { start: i64, end: i64 }
impl Model for Range { type Ty = Range; }

trait Iterator
where
    Self: Model,
    Self::Item: Model,
{
    type Item;
    #[requires(Self::invariant(*self))]
    #[ensures(Self::invariant(!self))]
    #[ensures(result == None ==> Self::completed(self))]
    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, Seq::singleton(i), !self)))]
    fn next(&mut self) -> Option<Self::Item>;
    #[predicate] fn invariant(self) -> bool;
    #[predicate] fn completed(&mut self) -> bool;
    #[predicate] fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool;
    #[law]
    #[requires(Self::invariant(*a))]
    #[ensures(Self::produces(*a, Seq::empty(), *a))]
    fn produces_refl(a: &Self) {}
    #[law]
    #[requires(Self::produces(*a, s, *b))]
    #[requires(Self::produces(*b, t, *c))]
    #[ensures(Self::produces(*a, s.concat(t), *c))]
    fn produces_trans(a: &Self, s: Seq<<Self::Item as Model>::Ty>, b: &Self, t: Seq<<Self::Item as Model>::Ty>, c: &Self) {}
}

impl Iterator for Range {
    type Item = i64;
    fn next(&mut self) -> Option<i64> {
        if self.start < self.end { let item = self.start; self.start += 1; Some(item) }
        else { None }
    }
    #[predicate] fn invariant(self) -> bool {
        true
    }
    #[predicate] fn completed(&mut self) -> bool {
        *self == !self && self.start >= self.end
    }
    #[predicate] fn produces(self, v: Seq<Int>, o: Self) -> bool {
        self.end == o.end
        && self.start <= o.start
        && implies(v.len() > 0, o.start <= o.end)
        && v.len() == o.start - self.start
        && forall(|i: Int| implies(0 <= i && i < v.len(), v[i] == self.start + i))
    }
}


struct Map<I, F> { iter: I, func: F }
impl<I: Model, F> Model for Map<I, F> { type Ty = (<I as Model>::Ty, Closure<F>); }

impl<I: Iterator, B: Model, F: FnMut(I::Item) -> B> Map<I, F> where I::Item: Model
{
    #[predicate] fn next_precondition(iter: I, func: F) -> bool {
        forall(|e: <I::Item as Model>::Ty|
            forall(|i: <I as Model>::Ty|
                implies(I::produces(iter, Seq::singleton(e), i), pre!(func(e)))))
    }
    #[predicate] fn preservation_inv(iter: I, func: F) -> bool {
        forall(|s: Seq<<I::Item as Model>::Ty>|
            forall(|e1: <I::Item as Model>::Ty|
                forall(|e2: <I::Item as Model>::Ty|
                    forall(|i: <I as Model>::Ty|
                        forall(|f1: Closure<F>|
                            forall(|f2: Closure<F>|
                                forall(|b: B|
                                    implies(
                                        hist_inv!(func, f1)
                                        && I::produces(iter, s.push(e1).push(e2), i)
                                        && pre!(f1(e1))
                                        && post!(Mut::new(f1, f2)(e1), b),
                                        pre!(f2(e2))
                                    ))))))))
    }
    #[predicate] fn reinitialize() -> bool {
        forall(|cur: <I as Model>::Ty|
            forall(|fin: <I as Model>::Ty|
                forall(|f: Closure<F>|
                    implies(
                        I::completed(Mut::new(cur, fin)),
                        Self::next_precondition(fin, f) && Self::preservation_inv(fin, f)
                    ))))
    }
}

impl<I: Iterator, B: Model, F: FnMut(I::Item) -> B> Iterator for Map<I, F>
where I::Item: Model
{
    type Item = B;
    fn next(&mut self) -> Option<B> {
        match self.iter.next() { Some(v) => { Some((self.func)(v)) }
                                 None => None, }
    }
    #[predicate] fn invariant(self) -> bool {
        Self::reinitialize() && Self::preservation_inv(self.0, self.1) && I::invariant(self.0)
    }
    #[predicate] fn completed(&mut self) -> bool {
        I::completed(Mut::new((*self).0, (!self).0)) && (*self).1 == (!self).1
    }
    #[predicate] fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool {
        hist_inv!(self.1, o.1)
        && exists(|s: Seq<<I::Item as Model>::Ty>|
            exists(|fs: Seq<Closure<F>>|
                s.len() == visited.len()
                && I::produces(self.0, s, o.0)
                && fs.len() == visited.len() + 1
                && fs[0] == self.1
                && fs[visited.len()] == o.1
                && forall(|k: Int|
                    implies(
                        0 <= k && k < visited.len(),
                        hist_inv!(self.1, fs[k])
                        && post!(Mut::new(fs[k], fs[k + 1])(s[k]), visited[k])
                    ))))
    }
}

fn main() {}
