//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// What depends on the impl goes into a trait predicate that the trait's contract mentions: the call
// at `One` gets the impl's `is_value`, the call through `T: Get` the trait's guarantee.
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
        r == 1
    }

    fn get(&self) -> i64 {
        1
    }
}

fn via<T: Get>(t: &T) -> i64 {
    t.get()
}

fn main() {
    assert!(One.get() == 1);
    assert!(via(&One) >= 0);
}
