//@compile-flags: -C debug-assertions=off

// The marker is private, so that only the module of `Checked` says which `n` carries which `Kind`.
use thrust_models::Model;

mod checked {
    use std::marker::PhantomData;

    #[repr(transparent)]
    pub struct Checked<Kind> {
        pub n: i64,
        kind: PhantomData<Kind>,
    }
}
use checked::Checked;

impl<Kind> Model for Checked<Kind> {
    type Ty = <i64 as Model>::Ty;
}

#[thrust::callable]
fn cast<Kind>(n: &i64) -> &Checked<Kind> {
    unsafe { &*(n as *const i64 as *const Checked<Kind>) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
