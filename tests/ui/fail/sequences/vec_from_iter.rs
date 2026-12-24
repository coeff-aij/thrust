//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

fn collect<I: IntoIterator<Item = i64> + IntoIteratorSpec>(iter: I) -> Vec<i64> where I::IntoIter: IteratorSpec {
    Vec::from_iter(iter)
}

fn main() {
    let v = collect(Vec::new());
    assert!(v.len() == 1);
}
