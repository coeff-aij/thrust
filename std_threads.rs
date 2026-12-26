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

    /// Whether a `Mutex<T>` whose model is `mutex` may hold `value` while nobody has it locked:
    /// the predicate `T`'s `LockInvariant` impl writes, or one that Thrust infers for all
    /// mutexes of `T`.
    #[thrust::def::lock_invariant]
    #[thrust::def::model_operation]
    pub fn lock_invariant<T: Model>(_mutex: impl Model<Ty: model::Integer>, _value: T::Ty) -> bool
        where T::Ty: Sized
    {
        unimplemented!()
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

    // The number of the place in the program that made the mutex, 0 if it is not known. What the
    // mutex holds is not part of the model: `lock_invariant` says what it may be.
    impl<T: ?Sized> Model for std::sync::Mutex<T> {
        type Ty = model::Int;
    }

    // The mutex, and the value it holds while it is locked. A `Shared`, since the release of the
    // guard leaves the value in the mutex: the final value of a `&mut` in it is not known yet.
    #[thrust::def::lock_guard_model]
    impl<'a, T: ?Sized> Model for std::sync::MutexGuard<'a, T> where T: Model {
        type Ty = (model::Int, Shared<<T as Model>::Ty>);
    }

    impl<T> Model for std::sync::PoisonError<T> where T: Model {
        type Ty = <T as Model>::Ty;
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

// What a `Mutex` of the type holds while nobody has it locked, as RustHornBelt's invariant of a
// mutex and Verus's `RwLockPredicate`: `Mutex::new` and the release of a `MutexGuard` require it,
// and `lock` gives it. Without an impl, Thrust infers an invariant for each place that makes a
// mutex.
#[thrust_macros::context]
#[thrust::def::written_lock_invariant]
trait LockInvariant: thrust_models::Model {
    #[thrust_macros::predicate]
    fn lock_invariant(self) -> bool;
}

// `Mutex::new(value)`, which Thrust reads as a call of this with a number of its own for each
// place that calls it.
#[allow(dead_code)]
#[thrust::def::mutex_new_at]
#[thrust::trusted]
#[thrust_macros::requires(thrust_threads::lock_invariant::<T>(place, value))]
#[thrust_macros::ensures(result == place)]
fn mutex_new_at<T>(value: T, place: i64) -> std::sync::Mutex<T>
    where T: thrust_models::Model
{
    let _ = place;
    std::sync::Mutex::new(value)
}

// Trusted: a mutex is poisoned only by a panic while it is locked, which verified code does not
// do (as `join` assumes), so `lock`, `into_inner` and `get_mut` return `Ok`. The value is any that
// the invariant allows, since another thread may have had the lock before.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|guard: (
        thrust_models::model::Int,
        thrust_threads::Shared<<T as thrust_models::Model>::Ty>,
    )|
        result == Ok(guard)
            && guard.0 == *mutex
            && thrust_threads::lock_invariant::<T>(guard.0, *guard.1))
)]
fn _extern_spec_mutex_lock<T>(
    mutex: &std::sync::Mutex<T>,
) -> std::sync::LockResult<std::sync::MutexGuard<'_, T>>
    where T: thrust_models::Model
{
    std::sync::Mutex::lock(mutex)
}

// What a `MutexGuard` guards when it is released has to satisfy the invariant of its mutex: the
// obligation stands where the guard is dropped (`analyze::mutex`), so the value may break it while
// the mutex is locked. For the same reason `deref` and `deref_mut` do not promise the type
// invariant of the value: what the guard holds has it where the mutex's invariant says so.
#[thrust::extern_spec_fn]
#[thrust::open_inv_result]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == *(*guard).1)]
fn _extern_spec_mutex_guard_deref<'a, 'b, T>(guard: &'a std::sync::MutexGuard<'b, T>) -> &'a T
    where T: thrust_models::Model
{
    <std::sync::MutexGuard<'b, T> as std::ops::Deref>::deref(guard)
}

#[thrust::extern_spec_fn]
#[thrust::open_inv_result]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    *result == *(*guard).1 && !result == *(!guard).1 && (!guard).0 == (*guard).0
)]
fn _extern_spec_mutex_guard_deref_mut<'a, 'b, T>(
    guard: &'a mut std::sync::MutexGuard<'b, T>,
) -> &'a mut T
    where T: thrust_models::Model
{
    <std::sync::MutexGuard<'b, T> as std::ops::DerefMut>::deref_mut(guard)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|value: <T as thrust_models::Model>::Ty|
        result == Ok(value) && thrust_threads::lock_invariant::<T>(mutex, value))
)]
fn _extern_spec_mutex_into_inner<T>(mutex: std::sync::Mutex<T>) -> std::sync::LockResult<T>
    where T: thrust_models::Model
{
    std::sync::Mutex::into_inner(mutex)
}

// Nothing checks what is written through the `&mut`, so the mutex has the number 0 afterwards,
// whose invariant has to hold of every value.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    thrust_models::forall(|value: <T as thrust_models::Model>::Ty|
        thrust_threads::lock_invariant::<T>(
            thrust_models::model::int_lit::<thrust_models::model::Int>(0), value))
)]
#[thrust_macros::ensures(
    thrust_models::exists(|value: thrust_models::model::Mut<<T as thrust_models::Model>::Ty>|
        result == Ok(value)
            && thrust_threads::lock_invariant::<T>(*mutex, *value)
            && !mutex == 0)
)]
fn _extern_spec_mutex_get_mut<T>(mutex: &mut std::sync::Mutex<T>) -> std::sync::LockResult<&mut T>
    where T: thrust_models::Model
{
    std::sync::Mutex::get_mut(mutex)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == error)]
fn _extern_spec_poison_error_into_inner<T>(error: std::sync::PoisonError<T>) -> T
    where T: thrust_models::Model
{
    std::sync::PoisonError::into_inner(error)
}
