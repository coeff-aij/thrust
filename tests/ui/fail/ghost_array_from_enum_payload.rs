//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/ghost_array_from_enum_payload.rs`: the payload holds a `Vec`, whose length is not known.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::{Ghost, Model};

enum Entry {
    At((i64, Vec<i64>)),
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
