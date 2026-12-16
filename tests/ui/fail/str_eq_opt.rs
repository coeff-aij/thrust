//@compile-flags: -C debug-assertions=off

// `==` on `Option<&str>` is not equality of models (a `str` has none), so it has no
// specification: the call stops the analysis.
#[thrust::callable]
fn g(a: Option<&str>, b: Option<&str>) -> bool {
    a == b //~ ERROR: no specification of `<std::option::Option<&str> as std::cmp::PartialEq>::eq`
}

fn main() {}
