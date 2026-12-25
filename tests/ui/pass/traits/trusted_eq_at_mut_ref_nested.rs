//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `trusted_eq_at_mut_ref` through a generic function: the body of `eq` is analyzed at `W<&mut i64>`.

use thrust_models::Model;

struct W<A> {
    a: A,
}

impl<A: Model> Model for W<A> {
    type Ty = W<A::Ty>;
}

impl<A: PartialEq> PartialEq for W<A> {
    fn eq(&self, other: &W<A>) -> bool {
        self.a == other.a
    }
}

fn same<A: PartialEq + Model>(x: &W<A>, y: &W<A>) -> bool {
    *x == *y
}

fn main() {
    let mut x = 1_i64;
    let mut y = 1_i64;
    let same = same(&W { a: &mut x }, &W { a: &mut y });
    assert!(same);
}
