//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// Jump threading duplicates the block after the `if` for each value of `step`, and with it the
// temporaries that hold `*w` for the two derefs.

fn add(w: &mut &mut i64, c: bool) -> i64 {
    let step = if c { Some(1) } else { None };
    **w += 1;
    **w += 1;
    match step {
        Some(k) => k,
        None => 0,
    }
}

fn main() {
    let mut a = 1;
    let k = add(&mut &mut a, true);
    assert!(k == 1);
    assert!(a == 4);
}
