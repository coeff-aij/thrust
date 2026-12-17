//@check-pass
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, logic};
use thrust_models::Model;
// A generic function whose signature does not mention its type parameter, with a contract that
// names the parameter's logic function: at `via::<Lin>` the contract reads `Lin`'s `score`.
trait Score {
    #[logic]
    fn score(x: i32) -> i32;
    #[ensures(result == Self::score(x))]
    fn eval(x: i32) -> i32;
}
struct Lin;
impl Model for Lin { type Ty = (); }
impl Score for Lin {
    #[logic]
    fn score(x: i32) -> i32 {
        x
    }
    fn eval(x: i32) -> i32 { x }
}
#[ensures(result == T::score(x))]
fn via<T: Score>(x: i32) -> i32 { T::eval(x) }
fn main() {
    assert!(via::<Lin>(3) == 3);
}
