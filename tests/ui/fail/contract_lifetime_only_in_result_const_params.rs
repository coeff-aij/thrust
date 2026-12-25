//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

// The contract reads the const parameter it names, also where a lifetime that only the result
// names comes before it in the generic parameters of the function alone.

#[thrust_macros::requires(M > 0)]
#[thrust_macros::ensures(result == None)]
fn none<'a, const N: usize, const M: usize>() -> Option<&'a i64> {
    assert!(N > 0);
    None
}

fn main() {
    none::<0, 1>();
}
