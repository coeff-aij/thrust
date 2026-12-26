//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The impl's functions that make the ghosts are trusted, and what the ghosts keep holds no `&mut`.
use thrust_macros::{context, ensures, ghost, logic, proof_assert, requires};
use thrust_models::{Ghost, Model};

#[derive(PartialEq)]
struct Count(i64);

impl Model for Count {
    type Ty = Self;
}

trait Keep: Model<Ty = Self> + Sized {
    #[logic]
    fn keep(r: Self) -> Self;

    #[ensures(result == Self::keep(*r))]
    fn kept(r: &Ghost<Self>) -> Ghost<Self>;
}

impl Keep for Count {
    #[logic]
    fn keep(r: Count) -> Count {
        r
    }

    #[thrust::trusted]
    #[requires(true)]
    #[ensures(result == Count::keep(*r))]
    fn kept(r: &Ghost<Count>) -> Ghost<Count> {
        unimplemented!()
    }
}

#[context]
#[requires(true)]
#[ensures(true)]
fn tie<T: Keep>(mut g: Ghost<T>) {
    let r = &mut g;
    let current = ghost!(|r: &mut Ghost<T>| -> T { *r });
    *r = T::kept(&current);
    proof_assert!(|g: Ghost<T>, current: Ghost<T>| g == T::keep(current));
}

fn main() {
    tie::<Count>(ghost!(|| -> Count { Count(1) }));
}
