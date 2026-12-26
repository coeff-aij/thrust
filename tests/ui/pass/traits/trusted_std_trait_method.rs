//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trusted method of a std trait takes std.rs's contract of it, here `result == *self`, and writes
// none, as one of a local trait takes the trait's.

struct S {
    a: i64,
}

impl thrust_models::Model for S {
    type Ty = S;
}

impl PartialEq for S {
    fn eq(&self, other: &S) -> bool {
        self.a == other.a
    }
}

impl Clone for S {
    #[thrust::trusted]
    fn clone(&self) -> S {
        S { a: self.a }
    }
}

fn main() {
    let s = S { a: 1 };
    let t = s.clone();
    assert!(t.a == 1);
}
