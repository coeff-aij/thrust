//@compile-flags: -C debug-assertions=off

// A method's contract is written in one place: here the trait method and the impl method both
// write one. What depends on the impl goes into a trait predicate
// (`pass/traits/local_trait_impl_own_predicate.rs`).
use thrust_models::Model;
trait Get {
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result >= 0)]
    fn get(&self) -> i64;
}

struct One;

impl Model for One {
    type Ty = ();
}

impl Get for One {
    #[thrust_macros::ensures(result == 1)]
    fn get(&self) -> i64 { //~ ERROR: has a contract of its own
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
