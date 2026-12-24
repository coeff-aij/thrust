//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The body of a lemma over closures is checked at the types it is used at: at `T = &mut i64` the
// drop of `x` resolves nothing, so the lemma has to be given what it states.
use thrust_macros::{ensures, lemma, predicate, requires, use_lemma};
use thrust_models::model::Closure;
use thrust_models::Model;

trait Resolved: Model {
    #[predicate]
    fn resolved(self) -> bool;
}

impl Resolved for &mut i64 {
    #[predicate]
    fn resolved(self) -> bool {
        *self == !self
    }
}

#[lemma]
#[requires(<T as Resolved>::resolved(x))]
#[ensures(<T as Resolved>::resolved(x))]
fn dropped<T: Resolved, F: FnMut()>(x: T, f: Closure<F>) {}

#[requires(true)]
#[ensures(true)]
fn at_mut<F: FnMut()>(f: &F) {
    use_lemma!(forall(|x: &mut i64, f: Closure<F>| dropped(x, f)));
}

fn main() {
    at_mut(&|| ());
}
