// Its unknowns are in no query and come before `double`'s in the crate, so the query names
// `double`'s otherwise than the crate does, and the model is read back through the query's names.
fn uncalled(y: i64) -> i64 {
    y
}

fn double(x: i64) -> i64 {
    x + x
}

fn main() {
    assert!(double(2) == 4);
}
