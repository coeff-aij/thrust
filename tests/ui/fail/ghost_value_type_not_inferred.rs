//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Nothing fixes the value type of the `ghost!`: rustc asks for it at the `ghost!`.

fn main() {
    let _g = thrust_macros::ghost!(|n: i64| n);
    //~^ ERROR: type annotations needed
}
