//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// `W<U>`'s model is its content's, so its field is not a part of its model and is not looked into:
// `take` requires nothing of `w`.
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

struct W<U>(U);

impl<U: Model> Model for W<U> {
    type Ty = U::Ty;
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn take(w: W<Even>) -> i64 {
    0
}

fn main() {
    take(W(Even(1)));
}
