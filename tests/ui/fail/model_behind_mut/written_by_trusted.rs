//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// As `borrow_ended.rs`, with -1 written by a trusted function that promises nothing.
struct S<'a>(&'a mut i64);

impl<'a> Model for S<'a> {
    type Ty = (&'a mut u64,);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn write(s: S<'_>) {
    *s.0 = -1;
}

fn main() {
    let mut x = 1i64;
    write(S(&mut x));
    assert!(x >= 0);
}
