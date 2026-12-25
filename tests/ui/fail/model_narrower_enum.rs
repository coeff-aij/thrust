//@error-in-other-file: the field `0` of `Held` is used
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;
// As `model_narrower_than_field.rs`, with the field the payload of an enum: the model of a slot of
// an `i64` is that of a slot of a `u64`.
enum Slot<T> {
    Held(T),
}

impl Model for Slot<i64> {
    type Ty = Slot<<u64 as Model>::Ty>;
}

fn inner(slot: &mut Slot<i64>) -> &mut i64 {
    match slot {
        Slot::Held(n) => n,
    }
}

fn main() {
    let mut slot = Slot::Held(1);
    *inner(&mut slot) = -1;
    match slot {
        Slot::Held(n) => assert!(n >= 0),
    }
}
