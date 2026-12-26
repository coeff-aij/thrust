//@compile-flags: -C debug-assertions=off
// The fields of a union share their bytes, so the tuple of them is no model of it.
union Bits { //~ ERROR: has no `Model`
    a: u64,
    b: u64,
}

fn main() {
    let mut bits = Bits { b: 0 };
    bits.a = 5;
    assert!(unsafe { bits.b } == 0);
}
