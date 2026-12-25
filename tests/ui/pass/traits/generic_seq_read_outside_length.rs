//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contracts are proved for a type parameter from its law, also where they read an element outside
// the length. At an instance that element is a value of the type: a sequence of length 2 at
// `[i64; 2]`, and one whose payload is `>= 0` at `Option<usize>`.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::{Ghost, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    fn all_good(x: Self) {}
}

impl Good for [i64; 3] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 3
    }

    fn all_good(x: Self) {}
}

impl Good for Option<usize> {
    #[predicate]
    fn good(x: Self) -> bool {
        match x {
            Some(n) => n >= 0,
            None => true,
        }
    }

    fn all_good(x: Self) {
        if let Some(n) = x {
            let _n = n;
        }
    }
}

#[context]
#[requires(true)]
#[ensures(T::good(s[0]))]
fn first<T: Good>(s: Ghost<Seq<T::Ty>>, _t: T) {}

#[context]
#[requires(T::good(s[0]))]
#[ensures(T::good(s.push(t)[0]))]
fn pushed<T: Good>(s: Ghost<Seq<T::Ty>>, t: T) {}

fn main() {
    let z = 0i64;
    let e: Ghost<Seq<Seq<Int>>> = ghost!(|z: i64| -> Seq<Seq<Int>> { Seq::empty() });
    first(e, [z, z]);
    first(e, [z, z, z]);
    pushed(e, [z, z]);
    let o: Ghost<Seq<<Option<usize> as Model>::Ty>> =
        ghost!(|z: i64| -> Seq<<Option<usize> as Model>::Ty> { Seq::empty() });
    pushed(o, Some(1usize));
    assert!(z == 0);
}
