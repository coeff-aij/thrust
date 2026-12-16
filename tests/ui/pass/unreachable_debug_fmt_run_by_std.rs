//@check-pass
//@compile-flags: -C debug-assertions=off

// `#[thrust::unreachable]` needs no `Model` of the parameters: `Formatter` has none. `unwrap`
// would print `S` with its `fmt` on its way to a panic; std's body is not analyzed, so what it
// runs is std's responsibility, as a trusted body's calls are its author's.

pub struct S(i32);

impl std::fmt::Debug for S {
    #[thrust::unreachable]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "S({})", self.0)
    }
}

fn main() {
    let r: Result<i32, S> = Ok(1);
    let v = r.unwrap();
    assert!(v == 1);
}
