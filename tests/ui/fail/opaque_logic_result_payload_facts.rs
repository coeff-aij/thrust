//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_VERIFY_ONLY=main_with
// The twin of `pass/opaque_logic_result_payload_facts.rs`: the value of `pick` keeps only the
// facts of its result type, so `n >= 1` of its payload does not follow from them.

mod counts {
    #[thrust_macros::logic]
    #[thrust::opaque]
    pub fn pick(a: usize) -> (usize, Option<usize>) {
        if a > 0 { (a, Some(a - 1)) } else { (a, None) }
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(counts::pick(a).0 >= 0 && match counts::pick(a).1 {
    Some(n) => n >= 1,
    None => true,
})]
fn main_with(a: usize) {}

fn main() {
    main_with(3);
}
