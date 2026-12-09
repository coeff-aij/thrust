//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A derived `Debug::fmt` calls the `fmt` of each field, so the walk follows into the derived body
// and refuses a verified function that formats a value holding a field with an `#[thrust::ignored]`
// `fmt`.
use std::fmt;

struct Space(u32);

impl fmt::Debug for Space {
    #[thrust::ignored]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { //~ ERROR: a verified function can run it
        write!(f, "space {}", self.0)
    }
}

#[derive(Debug)]
struct Info {
    space: Space,
}

fn check(i: Info) -> u32 {
    if i.space.0 > 5 {
        panic!("unknown address space {i:?}");
    }
    i.space.0
}

fn main() {
    assert!(check(Info { space: Space(1) }) == 1);
}
