//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A derived `Debug` of plain fields formatted in a panic message passes: the walk follows the
// derived `fmt` as it follows std code, and reaches no ignored function.
#[derive(Debug)]
struct AddressSpace(u32);

fn check(a: AddressSpace) -> u32 {
    if a.0 > 5 {
        panic!("unknown address space {a:?}");
    }
    a.0
}

fn main() {
    assert!(check(AddressSpace(1)) == 1);
}
