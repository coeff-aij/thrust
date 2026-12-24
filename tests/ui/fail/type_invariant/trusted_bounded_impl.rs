//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -Aunused
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
// A trusted method of a bounded impl returns `Even`: its contract promises `Even`'s invariant at
// every instance, as it does outside the impl, whether or not the signature mentions the impl's
// type parameter elsewhere.
struct Even(i64);
impl Model for Even {
    type Ty = Self;
}
impl Invariant for Even {
    #[predicate]
    fn invariant(self) -> bool {
        self.0 % 2 == 0
    }
}
trait K {}
struct Z;
impl K for Z {}
struct W<T>(T);
impl<T: K> W<T> {
    #[thrust::trusted]
    #[requires(true)]
    #[ensures(result.0 >= 0)]
    fn mk() -> Even {
        Even(0)
    }
    #[thrust::trusted]
    #[requires(true)]
    #[ensures(result.0 >= 0)]
    fn mk_from(_t: &T) -> Even {
        Even(0)
    }
}
fn main() {
    let e = W::<Z>::mk();
    assert!(e.0 % 2 == 1);
    let e = W::<Z>::mk_from(&Z);
    assert!(e.0 % 2 == 0);
}
