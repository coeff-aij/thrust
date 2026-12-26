// A law of the other crate's trait and one of a trait of this crate are proved by each other.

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

trait K: Model {
    #[law]
    #[ensures(<i64 as L<X>>::r())]
    fn k();
}

impl K for X {
    #[law]
    fn k() {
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
        <X as K>::k()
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
