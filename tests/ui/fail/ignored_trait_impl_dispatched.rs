//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g`'s contract is verified once and reused at `S`. Its `==` on `&T` runs std's impl for
// references, whose specification holds only if `T`'s `eq` meets the trait's, which an ignored
// body is not checked against: at `S` the call runs the panicking `eq`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
struct S(i32);

impl Model for S {
    type Ty = Self;
}

impl PartialEq for S {
    #[thrust::ignored]
    fn eq(&self, _o: &S) -> bool { //~ ERROR: a verified function can run it
        assert!(false);
        true
    }
}

#[requires(true)]
#[ensures(true)]
fn g<T: PartialEq + Model>(a: &T) -> bool {
    a == a
}

fn main() {
    let a = S(1);
    let _ = g(&a);
}
