//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables

// rustc lets a `match` omit `B`, which has no values. The logic has a value of it, which takes the
// last arm, in a Boolean `match` as in one of another type.
use std::convert::Infallible;
use thrust_models::model::Int;
use thrust_models::Model;

enum E {
    A(i64),
    B(Infallible),
    C,
}

impl Model for E {
    type Ty = Self;
}

#[thrust_macros::predicate]
fn is_a(e: E) -> bool {
    match e {
        E::C => false,
        E::A(_) => true,
    }
}

#[thrust_macros::logic]
fn tag(e: E) -> Int {
    match e {
        E::C => 0,
        E::A(_) => 1,
    }
}

#[thrust_macros::lemma]
#[thrust_macros::requires(e != E::C)]
#[thrust_macros::ensures(is_a(e) && tag(e) == 1)]
fn all_others_as_a(e: E) {}

fn main() {}
