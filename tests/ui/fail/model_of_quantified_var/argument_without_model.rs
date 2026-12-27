//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `Entry` has no `Model`, so `MyVec<Entry<K>>` has none: it is its fields, not the sequence that
// `lemma` is proved with.

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Seq, Model};

struct MyVec<T>(Vec<T>);

impl<T> PartialEq for MyVec<T> {
    #[thrust::trusted]
    fn eq(&self, other: &Self) -> bool {
        self.0.len() == other.0.len()
    }
}

impl<T: Model> Model for MyVec<T> {
    type Ty = Seq<<T as Model>::Ty>;
}

struct Entry<K> {
    key: K,
}

#[requires(true)]
#[ensures(forall(|v: MyVec<T>| v == v))]
fn lemma<T>() {}

#[requires(true)]
#[ensures(true)]
fn caller<K>() {
    lemma::<Entry<K>>();
    //~^ ERROR: `MyVec<Entry<K>>`, which a contract names, has another `Model`
    //~| HELP: with a `Model` for `Entry<K>`
}

fn main() {
    caller::<i64>();
}
