//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A quantified variable that stands for the payload of an enum value, without `THRUST_INT_RANGE`:
// `Result::expect`'s `requires(exists(|x| res == Ok(x)))` holds of a call's result known only to
// be `Ok`, and an iterator-like `next` contract `forall(|i| result == Some(i) ==> ..)` gives its
// conclusion about the payload the caller binds.
use thrust_models::forall;

#[thrust::trusted]
#[thrust_macros::ensures(matches!(result, Ok(_)))]
fn get() -> Result<u64, ()> {
    Ok(1)
}

#[thrust::trusted]
#[thrust_macros::ensures(forall(|i: u64| result == Some(i) ==> i < 10))]
fn next() -> Option<u64> {
    None
}

fn main() {
    let r = get();
    let _v = r.expect("ok");
    if let Some(i) = next() {
        assert!(i < 10);
    }
}
