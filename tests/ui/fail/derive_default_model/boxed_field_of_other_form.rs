//@compile-flags: -C debug-assertions=off

// The place of the field in the model has the form of the fields of `Range`, not of its model:
// `v.0.start` would be a `u64`.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Range {
    start: i64,
    end: i64,
}

impl Model for Range {
    type Ty = <i64 as Model>::Ty;
}

impl Default for Range {
    #[thrust::trusted]
    #[requires(true)]
    #[ensures(true)]
    fn default() -> Self {
        Range { start: -1, end: 0 }
    }
}

#[derive(Default)] //~ ERROR: has another form than the fields
struct V(Box<Range>);

impl Model for V {
    type Ty = (Box<(<u64 as Model>::Ty, <u64 as Model>::Ty)>,);
}

fn main() {
    let v = V::default();
    assert!(v.0.start >= 0);
}
