//@compile-flags: -Adead_code -C debug-assertions=off

// The forms `use_lemma!(forall(..))` does not take.

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn plain(_n: usize) {}

// Without a contract, whose formulas would need a model of `f`'s type.
#[thrust_macros::lemma]
fn of_fn(_f: fn(i64) -> i64) {}

fn uses() {
    // An argument computed from a binder: a quantified value is passed only as itself.
    thrust_macros::use_lemma!(forall(|m: usize| plain(m + 1))); //~ ERROR: an argument of a lemma in `use_lemma!(forall(..))` is a quantified value itself or names none; this one uses `m`
    // No binder.
    thrust_macros::use_lemma!(forall(|| plain(1))); //~ ERROR: `forall` in `use_lemma!` binds at least one value
    // A binder bound by a pattern.
    thrust_macros::use_lemma!(forall(|(m, _n): (usize, usize)| plain(m))); //~ ERROR: a value `forall` binds in `use_lemma!` is named by a plain identifier
    // A body that is not a call.
    thrust_macros::use_lemma!(forall(|m: usize| m)); //~ ERROR: the body of `forall` in `use_lemma!` is a call of a lemma
}

fn no_model() {
    // A binder of a type without a model.
    thrust_macros::use_lemma!(forall(|f: fn(i64) -> i64| of_fn(f))); //~ ERROR: the trait bound
}

fn main() {}
