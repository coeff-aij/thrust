//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The elements of a logic function's value have the facts of their type where those of its
// arguments do. `append`'s definition is checked to have them under that premise and `x >= 0`,
// `repeat`'s by the induction hypothesis at its recursive call, and `twice`'s by the facts of its
// calls. `get` reads them of `repeat(*l, k)`, a binding's argument, through the `:law` of the
// opaque declaration, and `get_twice` of `twice(*l, k)`.
use thrust_models::forall;
use thrust_models::model::{Int, Seq, UInt};
use thrust_models::Model;

impl Model for Pair {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Pair(u64, u64);

impl Model for Layout {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Layout {
    sizes: Vec<Pair>,
}

mod layouts {
    use super::Layout;

    #[thrust_macros::variant(n)]
    #[thrust_macros::logic]
    #[thrust::opaque]
    pub fn repeat(x: Layout, n: i64) -> Layout {
        if n <= 0 {
            x
        } else {
            repeat(x, n - 1)
        }
    }
}

#[thrust_macros::logic]
fn twice(x: Layout, n: i64) -> Layout {
    layouts::repeat(layouts::repeat(x, n), n)
}

#[thrust_macros::logic]
fn append(s: Seq<UInt>, x: u64) -> Seq<UInt> {
    s.push(x)
}

#[thrust_macros::ensures(forall(|s: Seq<Pair>, i: Int|
    !(s == layouts::repeat(*l, k).sizes && 0 <= i && i < s.len()) || s[i].0 >= 0))]
fn get(l: &Layout, k: i64) {}

#[thrust_macros::ensures(forall(|s: Seq<Pair>, i: Int|
    !(s == twice(*l, k).sizes && 0 <= i && i < s.len()) || s[i].1 >= 0))]
fn get_twice(l: &Layout, k: i64) {}

#[thrust_macros::ensures(forall(|s: Seq<UInt>| append(s, x).len() == s.len() + 1))]
fn grow(x: u64) {}

fn main() {}
