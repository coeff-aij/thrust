//@check-pass
//@compile-flags: -C debug-assertions=off

// A cast to a wrapper with a type invariant proves the invariant of the referent.
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

#[repr(transparent)]
struct Even(i64);

impl Model for Even {
    type Ty = <i64 as Model>::Ty;
}

impl Invariant for Even {
    #[predicate]
    fn invariant(self) -> bool {
        self % 2 == 0
    }
}

#[requires(*n % 2 == 0)]
#[ensures(*result == *n)]
fn as_even(n: &i64) -> &Even {
    unsafe { &*(n as *const i64 as *const Even) }
}

fn main() {}
