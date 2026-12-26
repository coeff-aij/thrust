//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// Constants of a tuple type: `(4,)` is evaluated to a scalar, `P` to memory that holds one.
const P: ((i64,), (i64, i64)) = ((1,), (2, 3));
const Q: (i64,) = (4,);

fn pick(p: ((i64,), (i64, i64))) -> i64 {
    (p.0).0 + (p.1).1
}

fn main() {
    let s = pick(P) + Q.0;
    assert!(s == 9);
}
