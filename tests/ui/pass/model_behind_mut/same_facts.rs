//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_models::{model, Model};
// A model that states no more of what is behind a `&mut` than the field does. It may state more
// beside the `&mut` and behind a `&`.
struct Twice<'a, 'b>(&'a mut &'b mut u64);

impl<'a, 'b> Model for Twice<'a, 'b> {
    type Ty = (&'a mut &'b mut u64,);
}

struct Wider<'a>(&'a mut u64);

impl<'a> Model for Wider<'a> {
    type Ty = (model::Mut<model::Int>,);
}

struct Beside<'a>(i64, &'a i64, &'a mut i64);

impl<'a> Model for Beside<'a> {
    type Ty = (u64, &'a u64, &'a mut i64);
}

struct Fixed<'a, const N: usize>(&'a mut [i64; N]);

impl<'a, const N: usize> Model for Fixed<'a, N> {
    type Ty = (&'a mut [i64; N],);
}

#[thrust::callable]
fn fixed<'a, const N: usize>(array: &'a mut [i64; N]) -> Fixed<'a, N> {
    Fixed(array)
}

fn main() {
    let mut x = 1u64;
    let mut p = &mut x;
    {
        let twice = Twice(&mut p);
    }
    *p = 2;
    assert!(x == 2);

    {
        let wider = Wider(&mut x);
    }
    assert!(x == 2);

    let mut y = 1i64;
    let z = 3i64;
    {
        let beside = Beside(4, &z, &mut y);
    }
    y = -1;
    assert!(y == -1);

    let mut array = [1, 2];
    {
        let fixed = fixed::<2>(&mut array);
    }
    array[0] = 3;
    assert!(array[0] == 3);
}
