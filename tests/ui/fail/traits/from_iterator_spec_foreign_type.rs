//@compile-flags: -C debug-assertions=off

// std.rs's `collect` and `from_iter` contracts hold of every `FromIteratorSpec` type, which is
// sound only where the type's `FromIterator` impl is checked against them. `Option`'s is std's,
// which Thrust does not check, so this impl would let the assertion below verify.

#[thrust_macros::context]
impl FromIteratorSpec<Option<i64>> for Option<Vec<i64>> {
//~^ ERROR: is implemented only where the crate implements the std trait it extends
    #[thrust_macros::predicate]
    fn from_iter_post(prod: Vec<Option<i64>>, res: Self) -> bool {
        res == None
    }
}

fn main() {
    let mut v = Vec::new();
    v.push(Some(1));
    let r: Option<Vec<i64>> = v.into_iter().collect();
    assert!(r.is_none());
}
