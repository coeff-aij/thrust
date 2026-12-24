//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A named reveal reveals only what it names: `user::make` names `bounds::big` but not
// `shapes::Shape::wide`, so its `ensures` on `wide` is not proved.

mod bounds {
    use thrust_macros::predicate;
    #[predicate]
    #[thrust::opaque]
    pub fn big(x: i64) -> bool {
        x > 10
    }
}

mod shapes {
    use thrust_macros::predicate;
    pub struct Shape;

    impl Shape {
        #[predicate]
        #[thrust::opaque]
        pub fn wide(x: i64) -> bool {
            x > 5
        }
    }
}

mod user {
    use crate::bounds::big;
    use crate::shapes::Shape;
    use thrust_macros::{ensures, requires};
    #[thrust::reveal(big)]
    #[requires(true)]
    #[ensures(big(result) && Shape::wide(result))]
    pub fn make() -> i64 {
        11
    }
}

fn main() {
    let _ = user::make();
}
