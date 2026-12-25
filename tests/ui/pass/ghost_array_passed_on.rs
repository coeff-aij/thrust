//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The arrays a ghost term takes from its arguments have the lengths of their types, those of a run
// and those of another ghost.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

type Rows = [[i64; 2]; 1];

#[requires(true)]
#[ensures(true)]
fn pass_on(a: Rows, g: Ghost<Rows>, p: (Rows, i64), m: &mut Rows) {
    let of_run: Ghost<Rows> = ghost!(|a: Rows| -> Rows { a });
    let of_ghost: Ghost<Rows> = ghost!(|g: Ghost<Rows>| -> Rows { g });
    let of_tuple: Ghost<(Rows, i64)> = ghost!(|p: (Rows, i64)| -> (Rows, i64) { p });
    let of_borrow: Ghost<Rows> = ghost!(|m: &mut Rows| -> Rows { *m });
    let of_row: Ghost<[i64; 2]> = ghost!(|a: Rows| -> [i64; 2] { a[0] });
}

fn main() {}
