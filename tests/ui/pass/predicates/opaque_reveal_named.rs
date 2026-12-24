//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `#[thrust::reveal(path, ..)]` names the opaque functions it reveals, from any module that sees
// them: `user::make` reveals `bounds::big` and the associated `Shape::wide` of another module,
// `shapes::inner::make` the private `Shape::narrow` of its parent module, and `shapes::both`
// combines the bare and the named form.

mod bounds {
    use thrust_macros::predicate;
    #[predicate]
    #[thrust::opaque]
    pub fn big(x: i64) -> bool {
        x > 10
    }
}

mod shapes {
    use crate::bounds::big;
    use thrust_macros::{ensures, predicate, requires};
    pub struct Shape;

    impl Shape {
        #[predicate]
        #[thrust::opaque]
        pub fn wide(x: i64) -> bool {
            x > 5
        }

        #[predicate]
        #[thrust::opaque]
        fn narrow(x: i64) -> bool {
            x < 20
        }
    }

    // Both forms combine: the module's opaque functions and the named ones.
    #[thrust::reveal]
    #[thrust::reveal(big)]
    #[requires(true)]
    #[ensures(Shape::wide(result) && big(result))]
    pub fn both() -> i64 {
        11
    }

    // A private function of a module is visible in its child modules, so they may reveal it.
    pub mod inner {
        use thrust_macros::{ensures, requires};
        #[thrust::reveal(super::Shape::narrow)]
        #[requires(true)]
        #[ensures(super::Shape::narrow(result))]
        pub fn make() -> i64 {
            11
        }
    }
}

mod user {
    use crate::bounds::big;
    use crate::shapes::Shape;
    use thrust_macros::{ensures, requires};
    #[thrust::reveal(big, Shape::wide)]
    #[requires(true)]
    #[ensures(big(result) && Shape::wide(result))]
    pub fn make() -> i64 {
        11
    }
}

fn main() {
    let _ = user::make();
    let _ = shapes::inner::make();
    let _ = shapes::both();
}
