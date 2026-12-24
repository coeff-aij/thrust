//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The twin of `pass/trust/unreachable_derived_debug.rs`: `W`'s `fmt`, entered from std under
// `requires(true)`, calls `Inner`'s derived `fmt`, which is unreachable.

#[derive(Debug)]
struct Inner(i32);

struct W(Inner);

impl std::fmt::Debug for W {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

fn main() {
    let _ = W(Inner(0));
    let r: Result<i32, W> = Ok(1);
    r.unwrap();
}
