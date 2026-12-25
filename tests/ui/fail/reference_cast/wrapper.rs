//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The final value of the source is that of the result, not the value it had at the cast.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[repr(transparent)]
struct Wrapper<T> {
    raw: [T],
}

impl<T: Model> Model for Wrapper<T> {
    type Ty = <[T] as Model>::Ty;
}

#[requires(true)]
#[ensures(*result == *raw && !raw == *raw)]
fn from_raw_mut<T>(raw: &mut [T]) -> &mut Wrapper<T> {
    let ptr: *mut [T] = raw;
    unsafe { &mut *(ptr as *mut Wrapper<T>) }
}

fn main() {}
