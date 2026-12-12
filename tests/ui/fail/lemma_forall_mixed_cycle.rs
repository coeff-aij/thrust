//@compile-flags: -Adead_code -C debug-assertions=off

// A cycle that mixes a quantified use and a plain call is a cycle: `ping` uses `pong` at every
// value, and `pong` calls `ping`.

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn ping(_n: usize) {
    thrust_macros::use_lemma!(forall(|m: usize| pong(m)));
}

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn pong(n: usize) {
    ping(n); //~ ERROR: mutual recursion between lemmas is not supported
}

fn main() {}
