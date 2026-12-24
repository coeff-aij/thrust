//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions

// An overflow in a lemma's body is an error, not a path that is dropped: the lemma's body never
// runs, and dropping the path would prove `false`.
#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(x < 255)]
fn has_successor(x: u8) {
    let _y = x + 1;
}

fn main() {
    let k = 3u8;
    thrust_macros::use_lemma!(has_successor(k));
    assert!(k < 255);
}
