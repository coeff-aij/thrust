//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off --cfg thrust_std_conformance --cfg broken_iterator_try_fold_control_flow
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_TRY_SPECS=1 THRUST_VERIFY_ONLY=std_transcriptions::** THRUST_SOLVER=tests/thrust-pcsat-wrapper
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![feature(try_blocks)]
#![allow(incomplete_features)]

// Fail twin of `pass/std_specs/option.rs`: `try_fold` at `ControlFlow` drops the first item, which
// its spec does not allow.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");
include!("../../../../std_try.rs");

#[path = "../../pass/std_specs/auxiliary/std_transcriptions.rs"]
mod std_bodies;

mod std_transcriptions {
    pub use crate::std_bodies::*;
    use crate::thrust_models;
    use crate::{IteratorSpec, _iter_spec_try_fold_control_flow_chain};
    use std::ops::ControlFlow;
    use thrust_models::{forall, Ghost, Model};
    use thrust_models::model::{Closure, Seq};

    impl<I, B, C, F> IteratorTryFoldControlFlowMethods<I, B, C, F> for StdBodies
    where
        I: IteratorSpec,
        I::Item: Model,
        B: Model,
        C: Model,
        F: FnMut(B, I::Item) -> ControlFlow<C, B>,
    {
        // `R` is `ControlFlow<C, B>`. The ghosts `gs`, `gaccs` and `gfs` are the items taken, the
        // accumulators and the closure's states before each call.
        fn iterator_try_fold(it: &mut I, init: B, mut f: F) -> ControlFlow<C, B> {
            let _skipped = it.next();
            let mut accum = init;
            let mut gs = thrust_macros::ghost!(|| -> Vec<I::Item> { Seq::empty() });
            let mut gaccs = thrust_macros::ghost!(|accum: B| -> Seq<<B as Model>::Ty> {
                Seq::singleton(accum)
            });
            let mut gfs = thrust_macros::ghost!(|f: F| -> Seq<Closure<F>> { Seq::singleton(f) });
            while let Some(x) = it.next() {
                thrust_macros::invariant!(|
                    it: &mut I,
                    accum: B,
                    f: F,
                    gs: Ghost<Vec<I::Item>>,
                    gaccs: Ghost<Seq<<B as Model>::Ty>>,
                    gfs: Ghost<Seq<Closure<F>>>,
                    old!(it): &mut I,
                    old!(init): B,
                    old!(f): F
                |
                    !it == !old!(it)
                    && I::inv(*it)
                    && _iter_spec_try_fold_control_flow_chain::<I, B, C, F>(
                        *old!(it),
                        old!(init),
                        old!(f),
                        gs,
                        *it,
                        gaccs,
                        gfs
                    )
                    && gaccs[gs.len()] == accum
                    && gfs[gs.len()] == f
                    && forall(|
                        s: Seq<<I::Item as Model>::Ty>,
                        it1: <I as Model>::Ty,
                        accs: Seq<<B as Model>::Ty>,
                        fs: Seq<Closure<F>>,
                        x: <I::Item as Model>::Ty,
                        it2: <I as Model>::Ty
                    |
                        (_iter_spec_try_fold_control_flow_chain::<I, B, C, F>(
                                *old!(it),
                                old!(init),
                                old!(f),
                                s,
                                it1,
                                accs,
                                fs
                            )
                            && I::produces(it1, Seq::singleton(x), it2))
                        ==> thrust_macros::pre!(fs[s.len()](accs[s.len()], x))));
                let gx = thrust_macros::ghost!(|x: I::Item| -> I::Item { x });
                accum = f(accum, x)?;
                gs = thrust_macros::ghost!(|
                    gs: Ghost<Vec<I::Item>>,
                    gx: Ghost<I::Item>
                | -> Vec<I::Item> { gs.push(gx) });
                gaccs = thrust_macros::ghost!(|
                    gaccs: Ghost<Seq<<B as Model>::Ty>>,
                    accum: B
                | -> Seq<<B as Model>::Ty> { gaccs.push(accum) });
                gfs = thrust_macros::ghost!(|gfs: Ghost<Seq<Closure<F>>>, f: F| -> Seq<Closure<F>> {
                    gfs.push(f)
                });
            }
            try { accum }
        }
    }
}

fn main() {}
