//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Closures whose types are left out in methods of generic trait impls. A method of a trait impl
// cannot add a bound its trait lacks, so `#[thrust_macros::context]` gives it no `Model` bounds:
// a closure that does not use the impl's type parameter needs none, and one whose types are that
// parameter needs the impl to state `D: Model`.
use thrust_models::Model;

#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<T, F: Fn(T) -> T>(x: T, f: F) -> T {
    f(x)
}

trait Run {
    fn run(&self) -> i64;
}

trait Get<D> {
    fn get(&self, d: D) -> D;
}

struct S<D> {
    d: D,
}

impl<D> Run for S<D> {
    fn run(&self) -> i64 {
        apply(3, #[thrust_macros::requires(x > 0)] #[thrust_macros::ensures(result == x + 1)] |x| x + 1)
    }
}

impl<E, D: Copy + Model> Get<D> for S<E> {
    fn get(&self, d: D) -> D {
        apply(d, #[thrust_macros::ensures(result == x)] |x| x)
    }
}

fn main() {
    let s = S { d: 1i64 };
    assert!(s.run() == 4);
    assert!(s.get(5i64) == 5);
}
