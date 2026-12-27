#[thrust::callable]
fn check(d: i32) {
    if d < 1 {
        return;
    }
    let mut i = 0;
    let _ = 10 / d;
    while i < 3 {
        thrust_macros::invariant!(|i: i32| i >= 1);
        i += 1;
    }
}

fn main() {
    check(2);
}
