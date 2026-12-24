//@check-pass
//@compile-flags: -C debug-assertions=off

// A derived `Debug::fmt` writes to a `Formatter`, which has no model, and is taken as
// `#[thrust::unreachable]`. `W`'s hand-written `fmt` is entered from std, which `unwrap` would
// print it with, under `requires(true)`; it does not run `Inner`'s.

#[derive(Debug)]
struct Inner(i32);

struct W(Inner);

impl std::fmt::Debug for W {
    fn fmt(&self, _f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        Ok(())
    }
}

fn main() {
    let _ = W(Inner(0));
    let r: Result<i32, W> = Ok(1);
    r.unwrap();
}
