//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The driver puts `#[thrust_macros::context]` on the items that need it, in the files rustc loads
// as source. `include_str!` reads the bytes, which stay as written (the file has no attribute and
// is 116 bytes), while `count` needs the attribute for the invariant of its `for` loop and gets it.
use core::ops::Range;
const INCLUDED: &str = include_str!("auxiliary/included.rs");
const _: () = assert!(INCLUDED.len() == 116);

fn count(n: u32) -> u32 {
    let mut total = 0;
    for _ in 0..n {
        thrust_macros::invariant!(|iter: Range<u32>| iter.start <= iter.end);
        total += 1;
    }
    total
}
