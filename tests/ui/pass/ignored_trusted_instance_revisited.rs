//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/ignored_trusted_instance_revisited.rs`: `S`'s `eq` is checked against the trait's spec,
// which `h`'s trusted contract relies on at `S`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
struct S(i32);

impl Model for S {
    type Ty = Self;
}

impl PartialEq for S {
    fn eq(&self, o: &S) -> bool {
        self.0 == o.0
    }
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == true)]
fn h<T: PartialEq + Model>(a: &T) -> bool {
    a == a
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn t1() {
    h(&S(0));
}

#[requires(true)]
#[ensures(true)]
fn a() {
    t1()
}

fn main() {
    let c = || {
        let s = S(1);
        assert!(h(&s));
    };
    c();
}
