//@check-pass
//@rustc-env: THRUST_CRATE_CONTEXT=1

// With THRUST_CRATE_CONTEXT=1 the driver puts `#[thrust_macros::context]` on the items that need
// it, in the files rustc loads as source. `include_str!` reads the bytes, which stay as written
// (the file has no attribute and is 116 bytes), while `id` needs the attribute for its generic
// `proof_assert!` and gets it.
const INCLUDED: &str = include_str!("auxiliary/included.rs");
const _: () = assert!(INCLUDED.len() == 116);

fn id<T>(t: T) -> T {
    thrust_macros::proof_assert!(|t: T| true);
    t
}
