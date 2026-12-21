//@error-in-other-file: Unsat
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A `Vec` reached through a field of a struct whose model is the struct itself
// keeps its real Rust type inside a formula, so the model's `.array` / `.length`
// are not spellable there. `.len()` and indexing are, and mean the same thing.
use thrust_macros::ensures;
use thrust_models::Model;
struct Rows {
    raw: Vec<i64>,
}

impl Model for Rows {
    type Ty = Self;
}

#[ensures(result.raw.len() == 2 && result.raw[0] == a && result.raw[1] == b)]
fn pair(a: i64, b: i64) -> Rows {
    let mut raw = Vec::new();
    // Both entries get `b`, so the promised `result.raw[0] == a` is false.
    raw.push(b);
    raw.push(b);
    Rows { raw }
}

fn main() {
    let r = pair(3, 4);
    assert!(r.raw.len() == 2);
    assert!(r.raw[0] == 3);
    assert!(r.raw[1] == 4);
}
