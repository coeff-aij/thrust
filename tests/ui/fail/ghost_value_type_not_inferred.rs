//@compile-flags: -C debug-assertions=off
// Nothing fixes the value type of the `ghost!`: rustc asks for it at the `ghost!`.

fn main() {
    let _g = thrust_macros::ghost!(|n: i64| n);
    //~^ ERROR: type annotations needed
}
