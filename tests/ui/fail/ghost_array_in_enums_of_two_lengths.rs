//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/ghost_array_in_enums_of_two_lengths.rs`: the array of one is taken for one of the other's length.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::{Ghost, Model};

enum Row<const N: usize> {
    Of([i64; N]),
}

impl<const N: usize> Model for Row<N> {
    type Ty = Row<N>;
}

#[requires(true)]
#[ensures(true)]
fn take(a: Row<2>, b: Row<3>) {
    let both: Ghost<(Row<2>, Row<3>)> = ghost!(|a: Row<2>, b: Row<3>| -> (Row<2>, Row<3>) {
        (a, b)
    });
    let taken: Ghost<[i64; 3]> = ghost!(|a: Row<2>, b: Row<3>| -> [i64; 3] {
        match a {
            Row::Of(row) => row,
        }
    });
}

fn main() {}
