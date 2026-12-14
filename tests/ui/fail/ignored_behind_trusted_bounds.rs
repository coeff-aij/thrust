//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `refl`'s trusted contract holds only where `T`'s `eq` meets the trait's spec. At `S`, whose `eq`
// is ignored and returns `false`, `main`'s assertion fails, so the bounds of a trusted instance
// that verified code runs must not select an ignored impl method.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
struct S(i32);

impl Model for S {
    type Ty = Self;
}

impl PartialEq for S {
    #[thrust::ignored]
    fn eq(&self, _o: &S) -> bool { //~ ERROR: a verified function can run it
        false
    }
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == true)]
fn refl<T: PartialEq + Model>(a: &T) -> bool {
    a == a
}

fn main() {
    let s = S(1);
    assert!(refl(&s));
}
