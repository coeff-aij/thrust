//@compile-flags: -C debug-assertions=off

// The body makes a reference to a third type on the way, which need not be aligned.
// `Wrapper` has the layout and the model of `[u8; 4]`.
use thrust_models::Model;

#[repr(transparent)]
struct Wrapper([u8; 4]);

impl Model for Wrapper {
    type Ty = <[u8; 4] as Model>::Ty;
}

#[thrust::callable]
fn cast(bytes: &[u8; 4]) -> &Wrapper {
    let word: &u32 = unsafe { &*(bytes as *const [u8; 4] as *const u32) }; //~ ERROR: taking a raw pointer is not supported: its model carries no information
    unsafe { &*(word as *const u32 as *const Wrapper) }
}

fn main() {}
