//@compile-flags: -C debug-assertions=off -C overflow-checks=on

// With overflow checks on, core's `sum` panics past `usize::MAX`; std.rs gives it no specification
// then, so its call stops the analysis.
fn main() {
    let mut v: Vec<usize> = Vec::new();
    v.push(usize::MAX);
    v.push(1);
    let _s: usize = v.into_iter().sum(); //~ ERROR: no specification of `<std::vec::IntoIter<usize> as std::iter::Iterator>::sum::<usize>`
}
