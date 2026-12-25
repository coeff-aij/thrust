//@compile-flags: -C debug-assertions=off -C opt-level=1
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// The optimized MIR no longer has the reference to a third type that the body makes on the way, a
// misaligned one here, so a cast is not read from it.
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
