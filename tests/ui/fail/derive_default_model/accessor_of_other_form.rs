//@compile-flags: -C debug-assertions=off

// Every trusted contract holds, but not that the model, the sum of the fields, is a `u64`.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

#[derive(Default)] //~ ERROR: has another form than the fields
struct Sum(Number, i64);

impl Model for Sum {
    type Ty = <u64 as Model>::Ty;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == *s)]
fn sum(s: &Sum) -> i64 {
    s.0 .0 + s.1
}

fn main() {
    assert!(sum(&Sum::default()) >= 0);
}
