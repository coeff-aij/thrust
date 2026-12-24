//@compile-flags: -C debug-assertions=off

// A pointer to a function without a specification stops the analysis where it is made, since every
// call through it would be under the same rule.
fn main() {
    let f: fn() -> u32 = std::process::id; //~ ERROR: no specification of `std::process::id`
    let _ = f();
}
