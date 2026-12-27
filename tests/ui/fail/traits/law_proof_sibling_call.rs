//@compile-flags: -C debug-assertions=off -A dead_code -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The two laws of `Spin` are proved by each other, at its own type, and do not hold.

use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::Model;

trait Pos: Model {
    #[predicate]
    fn pos(self) -> bool;

    #[law]
    #[requires(true)]
    #[ensures(Self::pos(*a))]
    fn all_pos(a: &Self);

    #[law]
    #[requires(true)]
    #[ensures(Self::pos(*a))]
    fn all_pos_again(a: &Self);
}

struct Spin(i64);

impl Model for Spin {
    type Ty = Spin;
}

impl Pos for Spin { //~ ERROR: a law may be proved by itself
    #[predicate]
    fn pos(self) -> bool {
        self.0 > 0
    }

    fn all_pos(a: &Spin) {
        Self::all_pos_again(a)
    }

    fn all_pos_again(a: &Spin) {
        Self::all_pos(a)
    }
}

fn main() {}
