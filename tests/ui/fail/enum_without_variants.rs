//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

// A lemma holds of every value of its parameters' sorts, and the sort of an enum without variants
// has one, so that the enum has no Rust value proves nothing.
enum Void {}

impl thrust_models::Model for Void {
    type Ty = Void;
}

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn absurd(v: Void) {
    match v {}
}

fn main() {}
