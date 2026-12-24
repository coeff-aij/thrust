//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_NO_INJECT_STD=1 THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=120
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![allow(incomplete_features)]

// `std_iterator_spec_laws.rs` under `THRUST_CHECK_OVERFLOW`, where the models of `Range` and
// `Enumerate` count in `UIntN`/`IntN`.
// The bodies of the injected std.rs are not analyzed in the crates it is injected into. Compiled
// here as an ordinary source file, its bodies are checked: each `IteratorSpec` impl proves
// `produces_refl` and `produces_trans` with an empty body.
// On fptprove 2493045c3 the `produces_trans` of `Enumerate` and `Zip` time out: their `produces`
// states the inner iterators' history under an existential, whose witness that build does not find.
// Fail twin: one more impl, whose `produces` bounds the end state even when nothing is produced
// but whose `inv` does not imply that bound, so `produces_refl` does not hold.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]
use thrust_macros::predicate;
use thrust_models::implies;
use thrust_models::{forall, Model, model::{Int, Seq}};
include!("../../../../std.rs");

#[derive(PartialEq)]
struct Countdown {
    n: i64,
}

impl Model for Countdown {
    type Ty = Countdown;
}

impl Iterator for Countdown {
    type Item = i64;

    #[thrust::trusted]
    #[thrust::callable]
    fn next(&mut self) -> Option<i64> {
        unimplemented!()
    }
}

impl IteratorSpec for Countdown {
    #[predicate]
    fn inv(self) -> bool {
        true
    }

    #[predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        o.n <= self.n && 0 <= o.n
        && visited.len() == self.n - o.n
        && forall(|i: Int| implies(0 <= i && i < visited.len(), visited[i] == self.n - i))
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        (*self).n <= 0 && *self == !self
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: Seq<<Self::Item as Model>::Ty>,
        b: &Self,
        bc: Seq<<Self::Item as Model>::Ty>,
        c: &Self,
    ) {
    }
}

fn main() {}
