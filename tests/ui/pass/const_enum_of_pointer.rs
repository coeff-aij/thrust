//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A constant enum that holds a reference has no tag of its own: null stands for the variant without it. The
// reference is read as one, whatever its offset in the allocation it points into.

const STR: Option<&'static str> = Some("a");
const PAIR: (i64, Option<&'static i64>) = (3, Some(&5));
const NO_PAIR: (i64, Option<&'static i64>) = (3, None);
static STATIC: Option<&'static i64> = Some(&5);

enum E {
    A,
    B(&'static i64),
}

const OTHER: (i64, E) = (1, E::B(&5));

struct P {
    text: Option<&'static str>,
    n: i64,
}

const STRUCT: P = P {
    text: Some("a"),
    n: 3,
};

fn main() {
    assert!(matches!(STR, Some(_)));
    assert!(PAIR.1.is_some());
    if let Some(x) = PAIR.1 {
        assert!(*x == 5);
    }
    assert!(NO_PAIR.1.is_none());
    assert!(STATIC.is_some());
    assert!(matches!(OTHER.1, E::B(_)));
    assert!(matches!(STRUCT.text, Some(_)));
    let promoted: &Option<&i64> = &Some(&5);
    assert!(promoted.is_some());
}
