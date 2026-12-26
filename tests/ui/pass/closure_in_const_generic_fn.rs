//@check-pass
//@compile-flags: -C debug-assertions=off

// As `closure_in_generic_fn.rs`, with a const parameter, whose query the default solver reads.

#[thrust::callable]
fn is_positive<const N: usize>(x: i64) -> bool {
    let f = |y: i64| y > 0;
    f(x)
}

fn main() {
    is_positive::<2>(1);
}
