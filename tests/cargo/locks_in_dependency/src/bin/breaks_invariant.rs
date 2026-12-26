#[path = "../counter_specs.rs"]
mod counter_specs;

fn main() {
    let counter = dep::new(1);
    let mut count = dep::lock(&counter);
    dep::set(&mut count, -1);
    drop(count);
    assert!(dep::get(&dep::lock(&counter)) > 0);
}
