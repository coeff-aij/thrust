//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off --cfg thrust_std_conformance --cfg broken_iterator_all_any
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_TRY_SPECS=1 THRUST_VERIFY_ONLY=std_transcriptions::** THRUST_SOLVER=tests/thrust-pcsat-wrapper
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![feature(try_blocks)]
#![allow(incomplete_features)]

// Fail twin of `pass/std_specs/option.rs`: `any` returns `false` at the item that stops it, which
// its spec gives only at completion.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");
include!("../../../../std_try.rs");

#[path = "../../pass/std_specs/auxiliary/std_transcriptions.rs"]
mod std_bodies;

mod std_transcriptions {
    pub use crate::std_bodies::*;
    use crate::thrust_models;
    use crate::{IteratorSpec, _iter_spec_short_circuit_chain};
    use thrust_models::{forall, Ghost, Model};
    use thrust_models::model::{Closure, Seq};

    impl<I, F> IteratorMethods<I, F> for StdBodies
    where
        I: IteratorSpec,
        I::Item: Model,
        F: FnMut(I::Item) -> bool,
    {
        // The ghosts `s` and `fs` are the items taken and the predicate's states before each.
        fn iterator_any(it: &mut I, mut f: F) -> bool {
            let mut s = thrust_macros::ghost!(|| -> Vec<I::Item> { Seq::empty() });
            let mut fs = thrust_macros::ghost!(|f: F| -> Seq<Closure<F>> { Seq::singleton(f) });
            while let Some(x) = it.next() {
                thrust_macros::invariant!(|
                    it: &mut I,
                    f: F,
                    s: Ghost<Vec<I::Item>>,
                    fs: Ghost<Seq<Closure<F>>>,
                    old!(it): &mut I,
                    old!(f): F
                |
                    !it == !old!(it)
                    && I::inv(*it)
                    && _iter_spec_short_circuit_chain::<I, F>(*old!(it), old!(f), s, *it, fs, true)
                    && fs[s.len()] == f
                    && forall(|
                        s: Seq<<I::Item as Model>::Ty>,
                        it1: <I as Model>::Ty,
                        fs: Seq<Closure<F>>,
                        x: <I::Item as Model>::Ty,
                        it2: <I as Model>::Ty
                    |
                        (_iter_spec_short_circuit_chain::<I, F>(
                                *old!(it),
                                old!(f),
                                s,
                                it1,
                                fs,
                                true
                            )
                            && I::produces(it1, Seq::singleton(x), it2))
                        ==> thrust_macros::pre!(fs[s.len()](x))));
                let gx = thrust_macros::ghost!(|x: I::Item| -> I::Item { x });
                if f(x) {
                    return false;
                }
                s = thrust_macros::ghost!(|
                    s: Ghost<Vec<I::Item>>,
                    gx: Ghost<I::Item>
                | -> Vec<I::Item> { s.push(gx) });
                fs = thrust_macros::ghost!(|fs: Ghost<Seq<Closure<F>>>, f: F| -> Seq<Closure<F>> {
                    fs.push(f)
                });
            }
            false
        }

        // Not under test: it does not return.
        fn iterator_all(_it: &mut I, _f: F) -> bool {
            loop {}
        }
    }
}

fn main() {}
