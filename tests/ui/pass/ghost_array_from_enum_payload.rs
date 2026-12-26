//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An array inside the payload of an enum has its length where the payload is taken out.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::{Ghost, Model};

enum Entry {
    At((i64, [i64; 2])),
}

impl Model for Entry {
    type Ty = Entry;
}

#[requires(true)]
#[ensures(true)]
fn take(entry: Entry) {
    let array: Ghost<[i64; 2]> = ghost!(|entry: Entry| -> [i64; 2] {
        match entry {
            Entry::At(payload) => payload.1,
        }
    });
}

fn main() {}
