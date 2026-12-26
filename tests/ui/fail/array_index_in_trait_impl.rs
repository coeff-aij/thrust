//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract bounds `i` by the length of the array, not by the length its type gives.

trait Get {
    fn get(&self, i: usize) -> i64;
}

impl<const N: usize> Get for [i64; N] {
    #[thrust_macros::requires(i <= (*self).len())]
    #[thrust_macros::ensures(result == (*self)[i])]
    fn get(&self, i: usize) -> i64 {
        self[i]
    }
}

fn main() {}
