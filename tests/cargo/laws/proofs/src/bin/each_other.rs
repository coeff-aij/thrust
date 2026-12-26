// The laws of `i64` and `u8` are proved by each other.

use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::Model;

use laws::L;

struct X;

impl Model for X {
    type Ty = X;
}

impl laws::Model for X {
    type Ty = X;
}

impl L<X> for u8 {
    #[predicate]
    fn r() -> bool {
        false
    }

    #[law]
    fn always() {
        <i64 as L<X>>::always()
    }
}

impl L<X> for i64 {
    #[predicate]
    fn r() -> bool {
        false
    }

    #[law]
    fn always() {
        <u8 as L<X>>::always()
    }
}

#[requires(true)]
#[ensures(<i64 as L<X>>::r())]
fn use_law() {
    <i64 as L<X>>::always()
}

fn main() {
    use_law();
    assert!(false);
}
