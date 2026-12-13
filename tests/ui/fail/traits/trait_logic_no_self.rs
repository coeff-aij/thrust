//@error-in-other-file: Unsat
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, logic};
use thrust_models::Model;
// As the pass twin, with `eval` returning `x + 1`: at the impl, `Self::score` is the impl's
// `x`, which `eval` does not meet.
trait Score {
    #[logic]
    fn score(x: i32) -> i32;

    #[ensures(result == Self::score(x))]
    fn eval(x: i32) -> i32;
}

struct Lin;
impl Model for Lin {
    type Ty = ();
}

impl Score for Lin {
    #[logic]
    fn score(x: i32) -> i32 {
        x
    }

    fn eval(x: i32) -> i32 {
        x + 1
    }
}

fn main() {}
