//@error-in-other-file: would promise the invariant
//@compile-flags: -Adead_code -C debug-assertions=off -Aunused
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
// As `pass/type_invariant/trusted_bounded_impl.rs`, with the result of the trusted method of the
// type parameter itself: its contract was written over `T`, so at `T = Even` it cannot promise
// `Even`'s invariant.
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
impl K for Even {}
struct W<T>(T);
impl<T: K> W<T> {
    #[thrust::trusted]
    #[requires(true)]
    #[ensures(true)]
    fn id(t: T) -> T {
        t
    }
}
fn main() {
    let e = W::<Even>::id(Even(0));
    assert!(e.0 % 2 == 0);
}
