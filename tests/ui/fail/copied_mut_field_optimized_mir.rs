//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=1
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// GVN would keep a copy of `p.r` in the local the borrow was made in, write through that local, and
// pass `p` on after the write.

struct P<'a> {
    r: &'a mut i64,
    s: &'a mut i64,
}

fn set(p: P<'_>) {
    *p.r = 5;
}

fn main() {
    let mut x = 1;
    let mut y = 2;
    let p = P {
        r: &mut x,
        s: &mut y,
    };
    *p.r += 1;
    *p.s += 1;
    set(p);
    assert!(x == 6);
}
