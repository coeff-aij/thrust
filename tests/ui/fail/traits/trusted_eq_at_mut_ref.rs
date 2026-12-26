//@error-in-other-file: whose body is not analyzed
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// std.rs's contract of `eq` does not cover `W<&mut i64>`, whose model holds the final values, and the body is
// trusted: the call has no contract.

use thrust_models::Model;

struct W<A> {
    a: A,
}

impl<A: Model> Model for W<A> {
    type Ty = W<A::Ty>;
}

impl<A: PartialEq> PartialEq for W<A> {
    #[thrust::trusted]
    fn eq(&self, other: &W<A>) -> bool {
        self.a == other.a
    }
}

fn main() {
    let mut x = 1_i64;
    let mut y = 1_i64;
    let same = W { a: &mut x } == W { a: &mut y };
    assert!(false);
}
