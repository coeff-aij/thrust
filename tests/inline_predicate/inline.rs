use thrust_macros::{ensures, predicate, requires};
use thrust_models::{forall, implies, model::Int};

#[predicate(inline)]
fn below(s: &[i64], bound: i64) -> bool {
    forall(|k: Int| implies(0 <= k && k < s.len(), s[k] < bound))
}

#[requires(below(s, bound) && s.len() > 0)]
#[ensures(below(s, bound) && result < bound)]
fn first(s: &[i64], bound: i64) -> i64 {
    s[0]
}

fn main() {}
