//@no-rustfix
//@compile-flags: -C debug-assertions=off
// `choose!` still writes its value type: it has no relation to infer it by.

use thrust_models::model::Int;

fn main() {
    let _w = thrust_macros::choose!(|n: i64| thrust_models::exists(|k: Int| k == n)); //~ ERROR: choose expression must have an explicit type
}
