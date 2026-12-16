//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_TRY_SPECS=1

// Hand-written `Debug::fmt` impls through an integer's `Debug`, `Formatter::write_str` and
// `Vec`'s `Debug`. Each is checked against the contract std.rs gives `Debug::fmt`, which accepts
// every argument, since std runs it with any formatter: `Hash`'s panics at zero.
use std::fmt;

struct Hash(u64);

impl fmt::Debug for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        assert!(self.0 != 0);
        self.0.fmt(f)
    }
}

enum Endian {
    Little,
    Big,
}

impl Endian {
    fn as_str(&self) -> &'static str {
        match self {
            Self::Little => "little",
            Self::Big => "big",
        }
    }
}

impl fmt::Debug for Endian {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

struct Indexed<T> {
    raw: Vec<T>,
}

impl<T: fmt::Debug> fmt::Debug for Indexed<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.raw, f)
    }
}

#[thrust::callable]
fn show(h: &Hash, e: &Endian, v: &Indexed<Hash>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Debug::fmt(h, f)?;
    fmt::Debug::fmt(e, f)?;
    fmt::Debug::fmt(v, f)
}

fn main() {}
