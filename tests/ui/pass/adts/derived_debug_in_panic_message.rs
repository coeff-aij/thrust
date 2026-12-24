//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A derived `Debug` of plain fields formatted in a panic message passes: the derived `fmt` is
// taken as `#[thrust::unreachable]`, and only std code reaches it, through the format arguments.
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
