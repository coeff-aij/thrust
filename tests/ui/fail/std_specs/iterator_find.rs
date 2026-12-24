//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off --cfg thrust_std_conformance --cfg broken_iterator_find
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_TRY_SPECS=1 THRUST_VERIFY_ONLY=std_transcriptions::** THRUST_SOLVER=tests/thrust-pcsat-wrapper
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![feature(try_blocks)]
#![allow(incomplete_features)]

// Fail twin of `pass/std_specs/option.rs`: `find` returns the first item the predicate rejects,
// which its spec does not allow.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");
include!("../../../../std_try.rs");

#[path = "../../pass/std_specs/auxiliary/std_transcriptions.rs"]
mod std_bodies;

mod std_transcriptions {
    pub use crate::std_bodies::*;
    use crate::thrust_models;
    use crate::{IteratorSpec, _iter_spec_find_chain};
    use thrust_models::{forall, Ghost, Model};
    use thrust_models::model::{Closure, Seq};

    impl<I, P> IteratorFindMethods<I, P> for StdBodies
    where
        I: IteratorSpec,
        I::Item: Model,
        P: FnMut(&I::Item) -> bool,
    {
        // The ghosts `s` and `fs` are the items taken and the predicate's states before each.
        fn iterator_find(it: &mut I, mut predicate: P) -> Option<I::Item> {
            let mut s = thrust_macros::ghost!(|| -> Vec<I::Item> { Seq::empty() });
            let mut fs = thrust_macros::ghost!(|predicate: P| -> Seq<Closure<P>> {
                Seq::singleton(predicate)
            });
            while let Some(x) = it.next() {
                thrust_macros::invariant!(|
                    it: &mut I,
                    predicate: P,
                    s: Ghost<Vec<I::Item>>,
                    fs: Ghost<Seq<Closure<P>>>,
                    old!(it): &mut I,
                    old!(predicate): P
                |
                    !it == !old!(it)
                    && I::inv(*it)
                    && _iter_spec_find_chain::<I, P>(*old!(it), old!(predicate), s, *it, fs)
                    && fs[s.len()] == predicate
                    && forall(|
                        s: Seq<<I::Item as Model>::Ty>,
                        it1: <I as Model>::Ty,
                        fs: Seq<Closure<P>>,
                        x: <I::Item as Model>::Ty,
                        it2: <I as Model>::Ty
                    |
                        (_iter_spec_find_chain::<I, P>(*old!(it), old!(predicate), s, it1, fs)
                            && I::produces(it1, Seq::singleton(x), it2))
                        ==> thrust_macros::pre!(fs[s.len()](&x))));
                let gx = thrust_macros::ghost!(|x: I::Item| -> I::Item { x });
                if !predicate(&x) {
                    return Some(x);
                }
                s = thrust_macros::ghost!(|
                    s: Ghost<Vec<I::Item>>,
                    gx: Ghost<I::Item>
                | -> Vec<I::Item> { s.push(gx) });
                fs = thrust_macros::ghost!(|
                    fs: Ghost<Seq<Closure<P>>>,
                    predicate: P
                | -> Seq<Closure<P>> { fs.push(predicate) });
            }
            None
        }
    }
}

fn main() {}
