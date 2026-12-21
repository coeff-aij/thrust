//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unused_parens
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1

use thrust_macros::{closure, ensures, law, lemma, predicate, requires};
use thrust_models::{FnParam, Model};
use thrust_models::implies;
use thrust_models::model::{Closure, Int, Mut, Seq, UInt};
use thrust_models::{exists, forall, Ghost};

// The iterator trait, local to the case study (rewrites.md R9): Creusot's `common.rs` as the
// Creusot benchmark cases of the fork declare it (tests/ui/pass/creusot/range.rs), with the
// predicates `produces`, `completed` and `invariant` (`true` unless the impl says otherwise), the
// laws `produces_refl` and `produces_trans`, which every impl inherits and Thrust checks at each
// impl, and `next` with Creusot's contract. It shadows std's `Iterator`.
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
    fn produces_trans(
        a: &Self,
        ab: Seq<<Self::Item as Model>::Ty>,
        b: &Self,
        bc: Seq<<Self::Item as Model>::Ty>,
        c: &Self,
    ) {
    }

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

pub struct DenseBitSet {
    words: Vec<u64>,
}

impl Model for DenseBitSet {
    type Ty = UInt;
}

pub struct BitIter {
    word: u64,
}

impl Model for BitIter {
    type Ty = UInt;
}

impl DenseBitSet {
    #[thrust::trusted]
    #[thrust::callable]
    #[ensures(result == *self)]
    fn iter(&self) -> BitIter {
        BitIter { word: 0 }
    }
}

impl Iterator for BitIter {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        self.next_bit()
    }

    #[predicate]
    fn invariant(self) -> bool {
        true
    }

    #[predicate]
    fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool {
        o + visited.len() == self
        && forall(|i: Int| implies(0 <= i && i < visited.len(), 0 <= visited[i] && visited[i] < 5))
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        *self == 0 && *self == !self
    }
}

// The trusted stub behind `next`: Thrust trusts a function only on its own contract, and the
// method of an impl of the local trait has the trait's.
impl BitIter {
    #[thrust::trusted]
    #[requires(<Self as Iterator>::invariant(*self))]
    #[ensures(
        <Self as Iterator>::invariant(!self)
        && (result == None ==> <Self as Iterator>::completed(self))
        && forall(|x: <usize as Model>::Ty|
            result == Some(x) ==> <Self as Iterator>::produces(*self, Seq::singleton(x), !self))
    )]
    fn next_bit(&mut self) -> Option<usize> {
        None
    }
}
// Rewrite (rewrites.md R8): a local `Map` in place of `iter::Map`, evaluation 1's adapter
// (tests/ui/pass/creusot/map.rs) on the local `Iterator`. The model is the inner iterator and
// the closure state; `produces` carries the input items `s` and the chain `fs` of closure states.
struct Map<I, F> {
    iter: I,
    func: F,
}

impl<I: Model, F> Model for Map<I, F> {
    type Ty = (<I as Model>::Ty, Closure<F>);
}

// Creusot's `next_precondition`, `preservation_inv`, `reinitialize` and `produces`, and the lemma
// that proves `produces_trans`.
impl<I, B, F> Map<I, F>
where
    I: Iterator,
    B: Model,
    F: FnMut(I::Item) -> B,
    I::Item: Model,
{
    #[requires(
        I::invariant(iter)
        && Self::reinitialize()
        && Self::preservation_inv(iter, func)
        && Self::next_precondition(iter, func)
    )]
    #[ensures(result.0 == iter && result.1 == func)]
    fn new(iter: I, func: F) -> Map<I, F> {
        Map { iter, func }
    }

    #[predicate]
    fn next_precondition(iter: I, func: F) -> bool {
        forall(|e: <I::Item as Model>::Ty|
            forall(|i: <I as Model>::Ty|
                implies(I::produces(iter, Seq::singleton(e), i), thrust_macros::pre!(func(e)))))
    }

    #[predicate]
    fn preservation_inv(iter: I, func: F) -> bool {
        forall(|s: Seq<<I::Item as Model>::Ty>|
            forall(|e1: <I::Item as Model>::Ty|
                forall(|e2: <I::Item as Model>::Ty|
                    forall(|i: <I as Model>::Ty|
                        forall(|f1: Closure<F>|
                            forall(|f2: Closure<F>|
                                forall(|b: <B as Model>::Ty|
                                    implies(
                                        thrust_macros::hist_inv!(func, f1)
                                        && I::produces(iter, s.push(e1).push(e2), i)
                                        && thrust_macros::pre!(f1(e1))
                                        && thrust_macros::post!(Mut::new(f1, f2)(e1), b),
                                        thrust_macros::pre!(f2(e2))
                                    ))))))))
    }

    #[predicate]
    fn reinitialize() -> bool {
        forall(|cur: <I as Model>::Ty|
            forall(|fin: <I as Model>::Ty|
                forall(|f: Closure<F>|
                    implies(
                        I::completed(Mut::new(cur, fin)),
                        Self::next_precondition(fin, f) && Self::preservation_inv(fin, f)
                    ))))
    }

    #[predicate]
    fn produces_at(s0: Self, visited: Vec<B>, o: Self, s: Seq<<I::Item as Model>::Ty>, fs: Seq<F>) -> bool {
        thrust_macros::hist_inv!(s0.1, o.1)
        && s.len() == visited.len()
        && I::produces(s0.0, s, o.0)
        && fs.len() == visited.len() + 1
        && fs[0] == s0.1
        && fs[visited.len()] == o.1
        && forall(|k: Int|
            implies(
                0 <= k && k < visited.len(),
                thrust_macros::hist_inv!(s0.1, fs[k])
                && thrust_macros::post!(Mut::new(fs[k], fs[k + 1])(s[k]), visited[k])
            ))
    }

    // `produces_at` of the joined witnesses: the input items concatenated and the closure states
    // joined at their shared state.
    #[ensures(forall(|sab: Seq<<I::Item as Model>::Ty>|
        forall(|sbc: Seq<<I::Item as Model>::Ty>|
            forall(|fab: Seq<Closure<F>>|
                forall(|fbc: Seq<Closure<F>>|
                    Self::produces_at(a, ab, b, sab, fab) && Self::produces_at(b, bc, c, sbc, fbc)
                    ==> Self::produces_at(
                        a,
                        ab.concat(bc),
                        c,
                        sab.concat(sbc),
                        fab.subsequence(0, ab.len()).concat(fbc)
                    ))))))]
    #[lemma]
    fn produces_trans_at(
        a: Ghost<Self>,
        ab: Ghost<Seq<<B as Model>::Ty>>,
        b: Ghost<Self>,
        bc: Ghost<Seq<<B as Model>::Ty>>,
        c: Ghost<Self>,
    ) {
    }
}

impl<I, B, F> Iterator for Map<I, F>
where
    I: Iterator,
    B: Model,
    F: FnMut(I::Item) -> B,
    I::Item: Model,
{
    type Item = B;

    fn next(&mut self) -> Option<B> {
        let pre = thrust_macros::ghost!(|self: &mut Self| -> Self { *self });
        let r = self.iter.next();
        match r {
            Some(v) => {
                let e = thrust_macros::ghost!(|v: <I as Iterator>::Item| -> <I as Iterator>::Item {
                    v
                });
                let b = (self.func)(v);
                let post = thrust_macros::ghost!(|self: &mut Self| -> Self { *self });
                let bm = thrust_macros::ghost!(|b: B| -> B { b });
                // Keeps `self` live at the snapshot `post`.
                let _keep = &*self;
                Some(b)
            }
            None => None,
        }
    }

    #[predicate]
    fn invariant(self) -> bool {
        Self::reinitialize()
        && Self::preservation_inv(self.0, self.1)
        && I::invariant(self.0)
        && Self::next_precondition(self.0, self.1)
    }

    #[predicate]
    fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool {
        thrust_macros::hist_inv!(self.1, o.1)
        && exists(|s: Seq<<I::Item as Model>::Ty>|
            exists(|fs: Seq<Closure<F>>| Self::produces_at(self, visited, o, s, fs)))
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        I::completed(Mut::new((*self).0, (!self).0)) && (*self).1 == (!self).1
    }

    fn produces_trans(
        a: &Self,
        ab: Seq<<Self::Item as Model>::Ty>,
        b: &Self,
        bc: Seq<<Self::Item as Model>::Ty>,
        c: &Self,
    ) {
        let ga = thrust_macros::ghost!(|a: &Self| -> Self { *a });
        let gb = thrust_macros::ghost!(|b: &Self| -> Self { *b });
        let gc = thrust_macros::ghost!(|c: &Self| -> Self { *c });
        let gab = thrust_macros::ghost!(|ab: Seq<<B as Model>::Ty>| -> Seq<<B as Model>::Ty> {
            ab
        });
        let gbc = thrust_macros::ghost!(|bc: Seq<<B as Model>::Ty>| -> Seq<<B as Model>::Ty> {
            bc
        });
        Self::produces_trans_at(ga, gab, gb, gbc, gc);
        // Keeps the parameters live at the snapshots above.
        let _live = (a, &ab, b, &bc, c);
    }
}

pub struct Wrapped<T> {
    raw: Vec<T>,
}

impl<T: Model> Model for Wrapped<T> {
    type Ty = <[T] as Model>::Ty;
}

impl<T> Wrapped<T> {
    #[thrust::trusted]
    #[requires(true)]
    #[ensures((!self).len() == (*self).len() + 1)]
    fn push(&mut self, value: T) {
        self.raw.push(value);
    }

    #[requires(true)]
    #[ensures(result == raw)]
    fn from_raw(raw: Vec<T>) -> Wrapped<T> {
        Wrapped { raw }
    }
}


// Rewrite (rewrites.md R8): `collect` with a verified body, in place of `Iterator::collect` into
// the collection: the collection is what the iterator produced before it completed.
#[requires(J::invariant(iter))]
#[ensures(exists(|visited: Seq<<T as Model>::Ty>, mid: <J as Model>::Ty, fin: <J as Model>::Ty|
    J::produces(iter, visited, mid) && J::completed(Mut::new(mid, fin)) && result == visited))]
fn collect_wrapped<T, J>(iter: J) -> Wrapped<T>
where
    T: Model,
    J: Iterator<Item = T>,
{
    let mut it = iter;
    J::produces_refl(&it);
    let mut v: Vec<T> = Vec::new();
    while let Some(x) = it.next() {
        thrust_macros::invariant!(|it: J, v: Vec<T>, iter: FnParam<J>|
            J::invariant(it) && J::produces(iter.at_entry(), v, it));
        v.push(x);
    }
    Wrapped::from_raw(v)
}

#[requires(true)]
#[ensures(result.len() == *set)]
fn collect_small(set: &DenseBitSet) -> Wrapped<u32> {
    collect_wrapped(Map::new(set.iter(), closure!(requires(i < 5), ensures(true), |i: usize| -> u32 {
        assert!(i < 5);
        i as u32
    })))
}

fn main() {}
