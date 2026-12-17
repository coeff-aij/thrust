//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A by-value `Vec<i32>` parameter, moved in the body, with its type and the result type left
// to inference from the bound of `apply` (a closure bound to a `let` first has no type
// for `v` when its body is checked, as without a contract).
#[thrust_macros::requires(thrust_macros::pre!(f(v)))]
#[thrust_macros::ensures(thrust_macros::post!(f(v), result))]
fn apply<F: FnOnce(Vec<i32>) -> usize>(v: Vec<i32>, f: F) -> usize {
    f(v)
}

fn main() {
    let mut v = Vec::new();
    v.push(1);
    let r = apply(
        v,
        thrust_macros::closure!(
            requires(v.len() > 0),
            ensures(result == v.len()),
            |v| {
                let w = v;
                w.len()
            },
        ),
    );
    assert!(r == 1);
}
