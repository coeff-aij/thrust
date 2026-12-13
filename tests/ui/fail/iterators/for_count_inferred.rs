//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_PER_INSTANCE_GENERICS=1 THRUST_SOLVER_TIMEOUT_SECS=120

// A `for` loop without a written invariant over a generic iterator: the postcondition names the
// sequence the iterator produces, so the inferred invariant relates the count to the loop's
// `produced`, which `#[thrust_macros::context]` keeps as for an annotated loop.
// Per instance, since PCSat refutes the fail twin at `0..10` but
// gives no answer over the abstract `produces` of the generic setting.
use thrust_macros::{context, ensures, requires};
use thrust_models::exists;
use thrust_models::model::{Mut, Seq};
use thrust_models::Model;

#[context]
#[requires(I::inv(it))]
#[ensures(exists(|s: Seq<<I::Item as Model>::Ty>, last: I::Ty, fin: I::Ty|
    I::produces(it, s, last) && I::completed(Mut::new(last, fin)) && result == s.len()))]
fn count<I: IteratorSpec>(it: I) -> usize
where
    I::Item: Model,
{
    let mut c = 0;
    for _x in it {
        c += 2;
    }
    c
}

fn main() {
    count(0..10i64);
}
