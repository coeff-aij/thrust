//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off

// An enum without variants has a datatype like any other, whose one constructor stands for no Rust
// value: code that has a value of it does not run.
enum Void {}

impl thrust_models::Model for Void {
    type Ty = Void;
}

#[thrust_macros::ensures(result == 1)]
fn read(r: Result<i64, Void>) -> i64 {
    match r {
        Ok(_) => 1,
        Err(v) => match v {},
    }
}

#[thrust_macros::ensures(false)]
fn absurd(v: Void) -> i64 {
    match v {}
}

fn main() {
    assert!(read(Ok(3)) == 1);
}
