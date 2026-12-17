//@compile-flags: -C debug-assertions=off
// A `mut p: &mut T` parameter is passed reborrowed and not returned, so a new reference the body
// gives it would stay in the copy: in place it is the host's `p` after the block. Assigning one,
// also through `&mut p`, is an error, also when the type is in parentheses.
#![allow(unused_parens)]
use thrust_macros::block_contract;
#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == 5)]
fn fresh() -> &'static mut i64 {
    Box::leak(Box::new(5))
}
fn main() {
    let mut a = 0i64;
    let mut p = &mut a;
    block_contract!(
        |mut p: &mut i64| -> ()
        ensures(!p == *p),
        {
            p = fresh(); //~ ERROR: the `&mut` parameter `p` of a `block_contract!` block is given a new reference
        }
    );
    let mut b = 0i64;
    let mut q = &mut b;
    block_contract!(
        |mut q: &mut i64| -> ()
        ensures(!q == *q),
        {
            let mut r = fresh();
            std::mem::swap(&mut q, &mut r); //~ ERROR: the `&mut` parameter `q` of a `block_contract!` block is given a new reference
        }
    );
    let mut c = 0i64;
    let mut s = &mut c;
    block_contract!(
        |mut s: (&mut i64)| -> ()
        ensures(!s == *s),
        {
            s = fresh(); //~ ERROR: the `&mut` parameter `s` of a `block_contract!` block is given a new reference
        }
    );
    assert!(*p == 0 && *q == 0 && *s == 0);
}
