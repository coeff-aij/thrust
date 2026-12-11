//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_VERIFY_ONLY=main_with
// `pick` is `#[thrust::opaque]` and no function that reveals it is analyzed here, but its value
// keeps the facts of its result type, also those of the `usize` in its `Option` payload, stated
// by the payload's selector: `n >= 0` holds without its definition.

mod counts {
    #[thrust_macros::logic]
    #[thrust::opaque]
    pub fn pick(a: usize) -> (usize, Option<usize>) {
        if a > 0 { (a, Some(a - 1)) } else { (a, None) }
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(counts::pick(a).0 >= 0 && match counts::pick(a).1 {
    Some(n) => n >= 0,
    None => true,
})]
fn main_with(a: usize) {}

fn main() {
    main_with(3);
}
