//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The pass twin with an `is_value` that the body satisfies and the trait's `result >= 0` does not.
use thrust_macros::predicate;
use thrust_models::Model;
trait Get: Model {
    #[predicate]
    fn is_value(self, r: i64) -> bool;

    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result >= 0 && Self::is_value(*self, result))]
    fn get(&self) -> i64;
}

struct One;

impl Model for One {
    type Ty = ();
}

impl Get for One {
    #[predicate]
    fn is_value(self, r: i64) -> bool {
        r == -1
    }

    fn get(&self) -> i64 {
        -1
    }
}

fn via<T: Get>(t: &T) -> i64 {
    t.get()
}

fn main() {
    assert!(One.get() == -1);
    assert!(via(&One) >= 0);
}
