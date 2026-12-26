//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An array at the end of a struct unsized to a slice, and a function pointer beside it: the slice
// has the elements of the array, and the pointer has no precondition.
use thrust_macros::{ensures, requires};

struct Tail<T: ?Sized> {
    call: fn(i64),
    items: T,
}

#[requires(true)]
#[ensures(true)]
fn show(x: i64) {
    assert!(true);
}

fn main() {
    let array: Tail<[i64; 2]> = Tail {
        call: show,
        items: [1, 2],
    };
    let slice: &Tail<[i64]> = &array;
    assert!(slice.items.len() == 2);
    (slice.call)(-1);
}
