//@error-in-other-file: a constant holding a trait object
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A constant that holds a trait object in an `Option` is refused like one that is a trait object.

trait Tr {
    #[thrust_macros::ensures(result == 1)]
    fn m(&self) -> i64;
}

struct S;

impl thrust_models::Model for S {
    type Ty = S;
}

impl Tr for S {
    fn m(&self) -> i64 {
        1
    }
}

const O: Option<&'static dyn Tr> = Some(&S);

fn main() {
    if let Some(_) = O {
        assert!(false);
    }
}
