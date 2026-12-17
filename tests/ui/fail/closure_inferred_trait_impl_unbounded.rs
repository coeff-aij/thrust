//@compile-flags: -C debug-assertions=off
//@no-rustfix
// A closure in a method of a generic trait impl whose parameter type, left out, is the impl's type
// parameter, which the impl does not bound by `Model`: the method cannot add a bound its trait
// lacks, so the clause asks for one. rustc reports it at the `#[thrust_macros::context]` the
// driver puts on the impl, on the line before it.

#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<T, F: Fn(T) -> T>(x: T, f: F) -> T {
    f(x)
}

trait Get<D> {
    fn get(&self, d: D) -> D;
}

struct S;

impl<D: Copy> Get<D> for S { //~^ ERROR: the trait bound `D: thrust_models::Model` is not satisfied
    fn get(&self, d: D) -> D {
        apply(d, #[thrust_macros::ensures(result == x)] |x| x)
    }
}

fn main() {
    assert!(S.get(4i64) == 4);
}
