//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The drop of a lemma's parameter runs no destructor: at `T = Diverges`, whose destructor does not
// return, it does not prove `false`.
use thrust_macros::{ensures, lemma, requires, use_lemma};
use thrust_models::model::Closure;
use thrust_models::Model;

struct Diverges(i64);

impl Model for Diverges {
    type Ty = Diverges;
}

impl Drop for Diverges {
    fn drop(&mut self) {
        loop {}
    }
}

#[lemma]
#[requires(true)]
#[ensures(false)]
fn dropped<T, F: FnMut()>(x: T, f: Closure<F>) {}

#[requires(true)]
#[ensures(true)]
fn at_diverges<F: FnMut()>(f: &F) {
    use_lemma!(forall(|x: Diverges, f: Closure<F>| dropped(x, f)));
}

fn main() {
    at_diverges(&|| ());
}
