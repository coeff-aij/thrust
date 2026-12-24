//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/formulas/quantifier_payload_witness.rs`: the `next` contract gives `i < 10` of
// the payload the caller binds, not `i < 9`, so the binder does not make the `forall` vacuous.
use thrust_macros::ensures;
use thrust_models::forall;

#[thrust::trusted]
#[ensures(matches!(result, Ok(_)))]
fn get() -> Result<u64, ()> {
    Ok(1)
}

#[thrust::trusted]
#[ensures(forall(|i| result == Some(i) ==> i < 10))]
fn next() -> Option<u64> {
    None
}

fn main() {
    let r = get();
    let _v = r.expect("ok");
    if let Some(i) = next() {
        assert!(i < 9);
    }
}
