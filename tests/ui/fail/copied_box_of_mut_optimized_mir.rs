//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=1
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// GVN would replace the move of the `Box` out of `x` by a copy, so that two places hold it: the one
// that is not used again would resolve the `&mut` in it before the write.

fn main() {
    let mut a = 1;
    {
        let x = Some(Box::new(&mut a));
        if let Some(b) = x {
            **b = 5;
        }
    }
    assert!(a == 1);
}
