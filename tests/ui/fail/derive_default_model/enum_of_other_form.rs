//@compile-flags: -C debug-assertions=off

// The range is that of a payload in the definition of the enum, not of a type argument.

use thrust_models::Model;

enum State {
    Off,
    On(u64),
}

#[derive(Default)] //~ ERROR: has another form than the fields
struct Switch(bool, i64);

impl Model for Switch {
    type Ty = State;
}

fn main() {
    Switch::default();
}
