//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A `#[thrust::callable]` block with a `&mut` parameter not written `mut`: `callable` supplies
// `requires(true)`, and the `ensures(!p == *p)` such a parameter gets is kept, so the body is
// checked not to write through `p` and the value behind it is known after the block. The body
// writes through `p`.
fn main() {
    let mut x = 3;
    let p = &mut x;
    let r = #[thrust::callable]
    thrust_macros::block_contract!(|p: &mut i64| -> i64 {
        *p += 1;
        *p
    });
    assert!(*p == 3);
    let _ = r;
}
