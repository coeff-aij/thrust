//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions

// A lemma's body never runs, so the result of its arithmetic has to be in the type's range, also
// where a program's path that overflows is dropped.
#[thrust_macros::lemma]
#[thrust_macros::requires(x < 255)]
#[thrust_macros::ensures(x < 255)]
fn has_successor(x: u8) {
    let _y = x + 1;
}

fn main() {
    let k = 3u8;
    thrust_macros::use_lemma!(has_successor(k));
    assert!(k < 255);
}
