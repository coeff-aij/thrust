//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// As `written_by_trusted.rs`, with a length `N` that the vector has when the struct is built.
struct Fixed<'a, const N: usize>(&'a mut Vec<i64>);

impl<'a, const N: usize> Model for Fixed<'a, N> {
    type Ty = (&'a mut [i64; N],);
}

#[requires((*vector).len() == N)]
#[ensures(true)]
fn fixed<'a, const N: usize>(vector: &'a mut Vec<i64>) -> Fixed<'a, N> {
    Fixed(vector)
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn grow(fixed: Fixed<'_, 2>) {
    fixed.0.push(3);
}

fn main() {
    let mut vector = vec![1, 2];
    grow(fixed::<2>(&mut vector));
    assert!(vector.len() == 2);
}
