//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::{exists, forall, model::{Closure, Int, Mut}};

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(exists(|g, i: Int|
    thrust_macros::post!(Mut::new(*f, g)(), i) && thrust_macros::post!(Mut::new(g, !f)(), result)))]
fn call_twice<F: FnMut() -> i32>(f: &mut F) -> i32 {
    f();
    f()
}

fn main() {
    let mut x = 1;
    let mut f = move || {
        x += 1;
        x
    };
    let r = call_twice(&mut f);
    assert!(r == 3);
}
