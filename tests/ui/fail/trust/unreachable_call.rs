//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The twin of `pass/trust/unreachable_call.rs`: the call of `helper` is reached, so its
// precondition `false` is refuted.

#[thrust::unreachable]
fn helper(_x: i32) -> i32 {
    unimplemented!()
}

fn main() {
    let x = 1;
    if x > 0 {
        helper(x);
    }
}
