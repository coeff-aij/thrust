//@check-pass
//@compile-flags: -Adead_code -Aunused
// `thrust::qualified_path` counts the paths of the annotation macros of `thrust_macros`, not of
// a macro a specification is written inside: `m::mk!` below is a qualified path that is no
// specification's.
#![deny(thrust::qualified_path)]

use thrust_macros::requires;

mod m {
    macro_rules! mk {
        ($($item:item)*) => { $($item)* };
    }
    pub(crate) use mk;
}

m::mk! {
    #[requires(x >= 0)]
    fn g(x: i64) {}
}

fn main() {}
