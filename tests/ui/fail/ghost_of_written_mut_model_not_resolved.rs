//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The ghost keeps a value whose fields hold no `&mut` but whose written model is one: the drop of
// the tuple does not resolve it.
use thrust_macros::{ensures, ghost, requires};
use thrust_models::model::{Int, Mut};
use thrust_models::{Ghost, Model};

struct Ptr(*mut i64);

impl Model for Ptr {
    type Ty = Mut<Int>;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == *g)]
fn as_ptr(g: &Ghost<&mut i64>) -> Ghost<Ptr> {
    unimplemented!()
}

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    let held = (as_ptr(&g), 1);
    *p = 5;
    let _held = held;
    assert!(n == 7); // it is 5
}
