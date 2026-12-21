use thrust_macros::{ensures, requires};
use thrust_models::{forall, implies, model::Int};

#[requires(forall(|k: Int| implies(0 <= k && k < s.len(), s[k] < bound)) && s.len() > 0)]
#[ensures(forall(|k: Int| implies(0 <= k && k < s.len(), s[k] < bound)) && result < bound)]
fn first(s: &[i64], bound: i64) -> i64 {
    s[0]
}

fn main() {}
