//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// An `Option`'s invariant is its payload's: the caller passes a `Some` whose `Even` breaks it.
struct Even(i64);

impl Model for Even {
    type Ty = Self;
}

#[thrust_macros::context]
impl Invariant for Even {
    #[thrust_macros::predicate]
    fn invariant(self) -> bool {
        self.0 % 2 == 0
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result % 2 == 0)]
fn get(o: Option<Even>) -> i64 {
    match o {
        Some(e) => e.0,
        None => 0,
    }
}

fn main() {
    get(None);
    get(Some(Even(9)));
}
