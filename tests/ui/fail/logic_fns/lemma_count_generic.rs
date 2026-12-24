//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
// The solver takes 21-27 s alone on one thread (measured 2026-11-10, coar:ce3cea65b) and exceeded 30 s under load; the timeout leaves margin.

use thrust_macros::{ensures, law, lemma, logic, predicate, requires};
use thrust_models::implies;
use thrust_models::forall;
use thrust_models::model::{Int, UInt};
use thrust_models::Model;

// The counting lemmas of lemma_count_*.rs over a slice of a generic index type, as rustc's
// `IndexVec` holds them: the counts read each entry through the trait's logic function
// `index_logic`, a forall function in the generic proofs, and `main` uses `last_high` at `u32`.
// `last_high` splits the entries at `b` as rustc does, by `checked_sub` and `I::new`.

trait Idx: Copy + Model
where
    <Self as Model>::Ty: Model<Ty = <Self as Model>::Ty>,
{
    #[logic]
    fn index_logic(self) -> usize;

    #[predicate]
    fn can_new(idx: UInt) -> bool;

    #[requires(Self::can_new(idx))]
    #[ensures(Self::index_logic(result) == idx)]
    fn new(idx: usize) -> Self;

    #[ensures(result == Self::index_logic(self))]
    fn index(self) -> usize;

    #[law]
    #[ensures(Self::index_logic(*x) >= 0)]
    fn index_nonneg(x: &Self);
}

impl Idx for u32 {
    #[logic]
    fn index_logic(self) -> usize {
        self
    }

    #[predicate]
    fn can_new(idx: UInt) -> bool {
        idx <= 4294967295usize
    }

    fn new(idx: usize) -> Self {
        assert!(idx <= u32::MAX as usize);
        idx as u32
    }

    fn index(self) -> usize {
        self as usize
    }

    fn index_nonneg(x: &u32) {}
}

#[logic]
#[thrust_macros::variant(k)]
fn occ<I: Idx>(x: usize, s: &[I], k: usize) -> usize
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if k <= 0 {
        0
    } else {
        occ::<I>(x, s, k - 1) + if I::index_logic(s[k - 1]) == x { 1 } else { 0 }
    }
}

#[logic]
#[thrust_macros::variant(k)]
fn cnt_lt<I: Idx>(s: &[I], k: usize, b: usize) -> usize
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if k <= 0 {
        0
    } else {
        cnt_lt::<I>(s, k - 1, b) + if I::index_logic(s[k - 1]) < b { 1 } else { 0 }
    }
}

#[lemma]
#[thrust_macros::variant(k)]
#[ensures(cnt_lt::<I>(s, k, b + 1) == cnt_lt::<I>(s, k, b) + occ::<I>(b, s, k))]
fn count_below_succ<I: Idx>(s: &[I], k: usize, b: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if k > 0 {
        count_below_succ(s, k - 1, b);
    }
}


#[logic]
#[thrust_macros::variant(k)]
fn cnt_ge<I: Idx>(s: &[I], k: usize, b: usize) -> usize
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if k <= 0 {
        0
    } else {
        cnt_ge::<I>(s, k - 1, b) + if I::index_logic(s[k - 1]) >= b { 1 } else { 0 }
    }
}

#[predicate]
fn distinct<I: Idx>(s: &[I], k: usize) -> bool
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    forall(|i: Int, j: Int| {
        implies(0 <= i && i < j && j < k, I::index_logic(s[i]) != I::index_logic(s[j]))
    })
}

#[lemma]
#[thrust_macros::variant(k)]
#[requires(forall(|i: Int| 0 <= i && i < k ==> I::index_logic(s[i]) != I::index_logic(x)))]
#[ensures(occ::<I>(I::index_logic(x), s, k) == 0)]
fn absent<I: Idx>(x: I, s: &[I], k: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if k > 0 {
        absent(x, s, k - 1);
    }
}

#[lemma]
#[thrust_macros::variant(k)]
#[requires(k <= s.len() && distinct::<I>(s, k))]
#[ensures(forall(|x: UInt| occ::<I>(x, s, k) <= 1))]
fn distinct_all_at_most_once<I: Idx>(s: &[I], k: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if k > 0 {
        distinct_all_at_most_once(s, k - 1);
        absent(s[k - 1], s, k - 1);
    }
}

#[lemma]
#[requires(k <= s.len() && distinct::<I>(s, k))]
#[ensures(occ::<I>(x, s, k) <= 1)]
fn distinct_at_most_once<I: Idx>(x: usize, s: &[I], k: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    distinct_all_at_most_once(s, k);
}

#[lemma]
#[thrust_macros::variant(k)]
#[requires(b == 0)]
#[ensures(cnt_lt::<I>(s, k, b) == 0)]
fn count_below_zero<I: Idx>(s: &[I], k: usize, b: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if k > 0 {
        count_below_zero(s, k - 1, b);
    }
}

#[lemma]
#[thrust_macros::variant(b)]
#[requires(forall(|x: UInt| x < b ==> occ::<I>(x, s, n) <= 1))]
#[ensures(cnt_lt::<I>(s, n, b) <= b)]
fn pigeonhole_count_below<I: Idx>(s: &[I], n: usize, b: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if b > 0 {
        pigeonhole_count_below(s, n, b - 1);
        count_below_succ(s, n, b - 1);
    } else {
        count_below_zero(s, n, b);
    }
}

#[lemma]
#[thrust_macros::variant(k)]
#[ensures(cnt_lt::<I>(s, k, b) + cnt_ge::<I>(s, k, b) == k)]
fn count_below_ge_total<I: Idx>(s: &[I], k: usize, b: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    if k > 0 {
        count_below_ge_total(s, k - 1, b);
    }
}

#[predicate]
fn distinct_below<I: Idx>(s: &[I], n: usize) -> bool
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    n == s.len()
    && distinct::<I>(s, n)
    && forall(|i: Int| implies(0 <= i && i < n, I::index_logic(s[i]) < n))
}

#[lemma]
#[requires(b <= n && distinct_below::<I>(s, n))]
#[ensures(cnt_ge::<I>(s, n, b) >= n - b)]
fn below_count<I: Idx>(s: &[I], n: usize, b: usize)
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    distinct_all_at_most_once(s, n);
    pigeonhole_count_below(s, n, b);
    count_below_ge_total(s, n, b);
}

#[requires(b < n && distinct_below::<I>(s, n) && forall(|j: UInt| j < n ==> I::can_new(j)))]
fn last_high<I: Idx>(s: &[I], n: usize, b: usize) -> I
where
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
{
    let mut low: Vec<I> = Vec::new();
    let mut high: Vec<I> = Vec::new();
    let mut t = 0;
    while t < n {
        thrust_macros::invariant!(|s: &[I], n: usize, b: usize, t: usize, high: Vec<I>| {
            t <= n
            && b < n
            && distinct_below::<I>(s, n)
            && forall(|j: UInt| j < n ==> I::can_new(j))
            && high.len() == cnt_ge::<I>(s, t, b)
        });
        let i = s[t];
        if let Some(j) = i.index().checked_sub(b) {
            high.push(I::new(j));
        } else {
            low.push(i);
        }
        t += 1;
    }
    thrust_macros::use_lemma!(below_count(s, n, b));
    high[n - b]
}

fn main() {
    let mut v: Vec<u32> = Vec::new();
    v.push(1);
    v.push(0);
    let _ = last_high(&v, 2, 1);
}
