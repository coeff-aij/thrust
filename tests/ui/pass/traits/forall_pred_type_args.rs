//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/forall_pred_type_args.rs`: `ok` at `(T, u8)`, at `T` and at
// `(T, Ch<'+'>)` follow from themselves.
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
trait Tr {
    #[predicate]
    fn ok(self) -> bool;
}

struct A;

impl Model for A {
    type Ty = A;
}

impl Tr for (A, u8) {
    #[predicate]
    fn ok(self) -> bool {
        true
    }
}

impl Tr for (A, i32) {
    #[predicate]
    fn ok(self) -> bool {
        false
    }
}

struct C(i64);
struct D(i64);

impl Model for C {
    type Ty = D;
}

impl Model for D {
    type Ty = D;
}

impl Tr for C {
    #[predicate]
    fn ok(self) -> bool {
        true
    }
}

impl Tr for D {
    #[predicate]
    fn ok(self) -> bool {
        false
    }
}

struct Ch<const X: char>;

impl<const X: char> Model for Ch<X> {
    type Ty = Ch<X>;
}

impl Tr for (A, Ch<'+'>) {
    #[predicate]
    fn ok(self) -> bool {
        true
    }
}

impl Tr for (A, Ch<'-'>) {
    #[predicate]
    fn ok(self) -> bool {
        false
    }
}

#[requires(<(T, u8) as Tr>::ok((x, a)) && a == 1 && b == 1)]
#[ensures(<(T, u8) as Tr>::ok((x, a)))]
fn f<T: Model>(x: T, a: u8, b: i32)
where
    (T, u8): Tr,
    (T, i32): Tr,
{
}

#[requires(T::ok(x))]
#[ensures(T::ok(x))]
fn g<T: Model + Tr>(x: T)
where
    T::Ty: Tr + Model<Ty = T::Ty>,
{
}

#[requires(<(T, Ch<'+'>) as Tr>::ok((x, p)))]
#[ensures(<(T, Ch<'+'>) as Tr>::ok((x, p)))]
fn h<T: Model>(x: T, p: Ch<'+'>, m: Ch<'-'>)
where
    (T, Ch<'+'>): Tr,
    (T, Ch<'-'>): Tr,
{
}

fn main() {
    f(A, 1, 1);
    g(C(1));
    h(A, Ch, Ch);
}
