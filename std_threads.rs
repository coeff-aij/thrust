/// The models of the types of `std::thread` and `std::sync`.
mod thrust_threads {
    use std::marker::PhantomData;

    use crate::thrust_models::{model, Model};

    /// The model of a pointer that several owners hold, such as `Arc`: that of a shared
    /// reference, without its lifetime. Dropping one owner says nothing of the final value of
    /// a `&mut` in the pointee, which another owner may still write through.
    #[thrust::def::shared_model]
    pub struct Shared<T: ?Sized>(PhantomData<T>);

    impl<T, U> PartialEq<U> for Shared<T> where U: Model<Ty = Self> {
        #[thrust::def::model_operation]
        fn eq(&self, _other: &U) -> bool {
            unimplemented!()
        }
    }

    impl<T> std::ops::Deref for Shared<T> {
        type Target = T;

        #[thrust::def::model_operation]
        fn deref(&self) -> &Self::Target {
            unimplemented!()
        }
    }

    impl<T: ?Sized> Model for std::sync::Arc<T> where T: Model {
        type Ty = Shared<<T as Model>::Ty>;
    }

    impl<T: ?Sized> Model for Shared<T> {
        type Ty = Shared<T>;
    }

    // What the thread is going to return, `None` if it never returns: known once the thread is
    // joined, as the final value of a `&mut` is once the borrow ends.
    impl<T> Model for std::thread::JoinHandle<T> where T: Model {
        type Ty = model::Final<Option<<T as Model>::Ty>>;
    }

    impl<'scope, T> Model for std::thread::ScopedJoinHandle<'scope, T> where T: Model {
        type Ty = model::Final<Option<<T as Model>::Ty>>;
    }

    // Whether the call of `thread::scope` returns, which it does only after every thread spawned
    // in it has.
    impl<'scope, 'env> Model for std::thread::Scope<'scope, 'env> {
        type Ty = model::Final<bool>;
    }

    // What a thread panicked with, boxed as the error of `join`: a type with one value, so that a
    // contract may compare the `Result`, as `Result::unwrap`'s does.
    impl Model for dyn std::any::Any + Send {
        type Ty = ();
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == x)]
fn _extern_spec_arc_new<T>(x: T) -> std::sync::Arc<T>
    where T: thrust_models::Model
{
    std::sync::Arc::new(x)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == **arc)]
fn _extern_spec_arc_deref<T>(arc: &std::sync::Arc<T>) -> &T
    where T: thrust_models::Model
{
    <std::sync::Arc<T> as std::ops::Deref>::deref(arc)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (result == None && !arc == *arc)
    || result == Some(thrust_models::model::Mut::new(**arc, *!arc))
)]
fn _extern_spec_arc_get_mut<T>(arc: &mut std::sync::Arc<T>) -> Option<&mut T>
    where T: thrust_models::Model
{
    std::sync::Arc::get_mut(arc)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == Ok(*arc) || result == Err(arc))]
fn _extern_spec_arc_try_unwrap<T>(arc: std::sync::Arc<T>) -> Result<T, std::sync::Arc<T>>
    where T: thrust_models::Model
{
    std::sync::Arc::try_unwrap(arc)
}

// Trusted: the closure runs at most once, with the captures it is given here. A thread that
// never returns has no result, so its postcondition, which holds of no result, is not promised.
// `spawn` panics when the system cannot make a thread, which is not considered.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(thrust_macros::pre!(f()))]
#[thrust_macros::ensures(
    !result == None || thrust_models::exists(|r| !result == Some(r) && thrust_macros::post!(f(), r))
)]
fn _extern_spec_thread_spawn<F, T>(f: F) -> std::thread::JoinHandle<T>
    where F: FnOnce() -> T + Send + 'static,
          T: thrust_models::Model + Send + 'static
{
    std::thread::spawn(f)
}

// Trusted: a thread of verified code does not panic, as Creusot's `join_unwrap` assumes, so `join`
// returns `Ok`. This leaves out the panics that are not reported: a stack overflow, want of memory,
// an arithmetic overflow that is not checked, and those of trusted code.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(thrust_models::exists(|r| !handle == Some(r) && result == Ok(r)))]
fn _extern_spec_join_handle_join<T>(
    handle: std::thread::JoinHandle<T>,
) -> std::thread::Result<T>
    where T: thrust_models::Model
{
    std::thread::JoinHandle::join(handle)
}

// The scope's model is whether the scope returns, which the body cannot tell while it runs.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    thrust_models::forall(|returns: thrust_models::model::Final<bool>| thrust_macros::pre!(f(returns)))
)]
#[thrust_macros::ensures(
    thrust_models::exists(|returns: thrust_models::model::Final<bool>|
        !returns && thrust_macros::post!(f(returns), result))
)]
fn _extern_spec_thread_scope<'env, F, T>(f: F) -> T
    where F: for<'scope> FnOnce(&'scope std::thread::Scope<'scope, 'env>) -> T,
          T: thrust_models::Model
{
    std::thread::scope(f)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(thrust_macros::pre!(f()))]
#[thrust_macros::ensures(
    (!(!*scope) && !result == None)
    || thrust_models::exists(|r| !result == Some(r) && thrust_macros::post!(f(), r))
)]
fn _extern_spec_scope_spawn<'scope, 'env, F, T>(
    scope: &'scope std::thread::Scope<'scope, 'env>,
    f: F,
) -> std::thread::ScopedJoinHandle<'scope, T>
    where F: FnOnce() -> T + Send + 'scope,
          T: thrust_models::Model + Send + 'scope
{
    std::thread::Scope::spawn(scope, f)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(thrust_models::exists(|r| !handle == Some(r) && result == Ok(r)))]
fn _extern_spec_scoped_join_handle_join<'scope, T>(
    handle: std::thread::ScopedJoinHandle<'scope, T>,
) -> std::thread::Result<T>
    where T: thrust_models::Model
{
    std::thread::ScopedJoinHandle::join(handle)
}
