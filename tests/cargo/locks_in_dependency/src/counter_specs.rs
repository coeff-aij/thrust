use crate::thrust_models::model::{int_lit, Int};
use crate::thrust_models::Model;
use crate::thrust_threads::{lock_invariant, Shared};

impl Model for dep::Counter {
    type Ty = Int;
}

impl<'a> Model for dep::Count<'a> {
    type Ty = (Int, Shared<Int>);
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(lock_invariant::<i64>(int_lit::<Int>(1), count))]
#[thrust_macros::ensures(result == 1)]
fn _extern_spec_new(count: i64) -> dep::Counter {
    dep::new(count)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result.0 == *counter && lock_invariant::<i64>(*counter, *result.1))]
fn _extern_spec_lock<'a>(counter: &'a dep::Counter) -> dep::Count<'a> {
    dep::lock(counter)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((!count).0 == (*count).0 && *(!count).1 == value)]
fn _extern_spec_set<'a, 'b>(count: &'b mut dep::Count<'a>, value: i64) {
    dep::set(count, value)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == *(*count).1)]
fn _extern_spec_get<'a, 'b>(count: &'b dep::Count<'a>) -> i64 {
    dep::get(count)
}
