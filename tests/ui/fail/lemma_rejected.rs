//@compile-flags: -Adead_code -C debug-assertions=off

// What would let a lemma fail to terminate, or `use_lemma!` assume a contract nothing proves.

use thrust_macros::{ensures, lemma};
#[lemma]
#[ensures(false)]
fn circular(k: usize) {
    circular(k) //~ ERROR: a lemma calling itself needs #[thrust_macros::variant(..)]
}

#[lemma]
#[ensures(false)]
fn spin() {
    loop {} //~ ERROR: a lemma or a law's proof cannot contain a loop
}

fn helper() {}

#[lemma]
fn calls_helper() {
    helper() //~ ERROR: a lemma or a law's proof calls only lemmas, logic functions, predicates, model operations and laws at a type parameter
}

#[lemma]
fn writes_through_raw(x: i64) {
    let p = &raw const x; //~ ERROR: a lemma cannot contain an `unsafe` block or a raw pointer
    unsafe { *(p as *mut i64) = 5 } //~ ERROR: a lemma cannot contain an `unsafe` block or a raw pointer
}

#[lemma]
unsafe fn unsafe_lemma() {} //~ ERROR: a lemma cannot be unsafe

#[lemma]
fn takes_mut(_x: &mut i64) {} //~ ERROR: a lemma cannot take a `&mut`

struct Wrapped<'a>(&'a mut i64);

#[lemma]
fn takes_wrapped_mut(w: Wrapped) { //~ ERROR: a lemma cannot take a `&mut`
    *w.0 = 5;
}

#[lemma]
fn takes_closure<F: FnOnce(i64) -> i64>(f: F) {
    let _ = Some(1i64).map(f); //~ ERROR: a lemma or a law's proof calls only lemmas, logic functions, predicates, model operations and laws at a type parameter
}

#[lemma]
fn calls_back<T: Ord>(a: T, b: T) {
    let _ = std::cmp::max(a, b); //~ ERROR: a lemma or a law's proof calls only lemmas, logic functions, predicates, model operations and laws at a type parameter
}

#[lemma]
fn passes_function() {
    let _ = Some(1i64).map(diverges_at); //~ ERROR: a lemma or a law's proof calls only lemmas, logic functions, predicates, model operations and laws at a type parameter
}

#[lemma]
fn ping(k: usize) {
    pong(k)
}

#[lemma]
fn pong(k: usize) {
    ping(k) //~ ERROR: mutual recursion between lemmas is not supported
}

#[ensures(false)]
fn diverges() {
    loop {}
}

#[ensures(false)]
fn diverges_at(_x: i64) -> i64 {
    loop {}
}

#[lemma]
fn fact() {}

fn more_than_a_lemma_call(mut x: i64) -> i64 {
    if thrust_models::__proof_branch() { //~ ERROR: `__proof_branch()` is only the condition of a `use_lemma!`, which makes one lemma call
        fact();
        x = 1;
    }
    x
}

fn kept_condition() -> bool {
    let taken = thrust_models::__proof_branch(); //~ ERROR: `__proof_branch()` is only the condition of a `use_lemma!`, which makes one lemma call
    if taken {
        fact();
    }
    taken
}

fn main() {
    thrust_macros::use_lemma!(diverges()); //~ ERROR: `__proof_branch()` is only the condition of a `use_lemma!`, which makes one lemma call
}
