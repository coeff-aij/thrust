//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Figure fig:law (iterator-full.tex), as printed. Changes: the attributes are imported by `use`;
// `#[context]` on the trait and the impl, and the struct `V` with `#[derive(PartialEq)]` and a
// `Model` impl, which the paper elides; a `main`.
use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

#[derive(PartialEq)]
struct V { v: i64 }
impl Model for V { type Ty = V; }

#[context]
trait Le {
    #[predicate] fn le(self, o: Self) -> bool;
    #[law] #[requires(Self::le(*a, *b) && Self::le(*b, *c))] #[ensures(Self::le(*a, *c))]
    fn le_trans(a: &Self, b: &Self, c: &Self);
}
#[context]
impl Le for V {
    #[predicate] fn le(self, o: Self) -> bool {
        self.v <= o.v
    }
    fn le_trans(a: &V, b: &V, c: &V) {}
}

fn main() {}
