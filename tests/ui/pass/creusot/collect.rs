//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=120
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::implies;
use thrust_models::FnParam;
use thrust_models::{exists, forall};
use thrust_models::model::Mut;
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

// Creusot's `collect` on the shared iterator specification, with a `FromIterator<T> for Vec<T>`.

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

    // `collect` delegates to `from_iter`; `self` in the ensures is the entry value.
    #[requires(Self::invariant(self))]
    #[ensures(exists(|pre: <Self as Model>::Ty|
        exists(|fin: <Self as Model>::Ty|
            Self::produces(self, result, pre) && Self::completed(Mut::new(pre, fin)))))]
    fn collect<B: FromIterator<Self::Item>>(self) -> B
    where
        Self: Sized,
        <Self as Model>::Ty: Model<Ty = <Self as Model>::Ty>,
        <Self::Item as Model>::Ty: Model<Ty = <Self::Item as Model>::Ty>,
    {
        B::from_iter(self)
    }
}

#[derive(PartialEq)]
struct Range {
    start: u32,
    end: u32,
}

impl Model for Range {
    type Ty = Range;
}

impl Iterator for Range {
    type Item = u32;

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

// `FromIterator<A>` reduced to `from_iter`; `Self: Model<Ty = Seq<..>>` lets `result` feed `produces`.
// Reflexivity by length: `Vec::new` only ensures `length == 0`.
trait FromIterator<A: Model>: Sized
where
    Self: Model<Ty = Seq<<A as Model>::Ty>>,
    <A as Model>::Ty: Model<Ty = <A as Model>::Ty>,
{
    #[requires(I::invariant(iter))]
    #[ensures(exists(|pre: <I as Model>::Ty|
        exists(|fin: <I as Model>::Ty|
            I::produces(iter, result, pre) && I::completed(Mut::new(pre, fin)))))]
    fn from_iter<I: Iterator<Item = A> + Model>(iter: I) -> Self
    where
        <I as Model>::Ty: Model<Ty = <I as Model>::Ty>;
}

impl<T: Model> FromIterator<T> for Vec<T>
where
    <T as Model>::Ty: Model<Ty = <T as Model>::Ty>,
{
    fn from_iter<I: Iterator<Item = T> + Model>(iter: I) -> Vec<T>
    where
        <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
    {
        let mut it = iter;
        I::produces_refl(&it);
        let mut v: Vec<T> = Vec::new();
        while let Some(x) = it.next() {
            thrust_macros::invariant!(|it: I, v: Vec<T>, iter: FnParam<I>|
                I::invariant(it) && I::produces(iter.at_entry(), v, it));
            v.push(x);
        }
        v
    }
}

#[requires(start <= end)]
#[ensures(
    result.len() == end - start
    && forall(|k: Int| 0 <= k && k < result.len() ==> result[k] == start + k)
)]
fn collect_range(start: u32, end: u32) -> Vec<u32> {
    let r = Range { start, end };
    r.collect::<Vec<u32>>()
}

fn main() {}
