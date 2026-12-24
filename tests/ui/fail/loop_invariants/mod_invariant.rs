//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

mod counter {
    use thrust_macros::invariant;
    pub fn count_to(n: i64) -> i64 {
        let mut i = 0_i64;
        while i < n {
            invariant!(|i: i64| i >= 1);
            i += 1;
        }
        i
    }
}

fn main() {
    assert!(counter::count_to(3) >= 0);
}
