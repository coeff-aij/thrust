// This file is injected to source code by Thrust

mod thrust_models {
    #[diagnostic::on_unimplemented(
        label = "`{Self}` has no model, which a specification using it needs",
        note = "if `{Self}` is a struct or enum of yours, `impl crate::thrust_models::Model for {Self} {{ type Ty = Self; }}` makes it its own model, with its type parameters after `impl`; if it is a type parameter, it needs the bound `crate::thrust_models::Model`"
    )]
    pub trait Model {
        #[thrust::def::model_ty]
        type Ty;
    }

    /// `==` on the type is equality of its models: the type holds no `&mut` (whose model also has
    /// the final value, which `==` does not read), float, raw or function pointer, or `Ghost` (which
    /// has no `PartialEq`, so `==` on a type holding one leaves it out).
    /// Thrust decides it from the type's structure (`analyze::model_eq`); the specs that state
    /// `PartialEq` as model equality are bounded by it, and so is a derived `eq`.
    #[thrust::def::model_eq]
    pub trait ModelEq {}

    pub mod model {
        use std::marker::PhantomData;

        /// The formula type of a parameter of type `&str`, which has no model: a specification
        /// can name it but neither compare it (Thrust rejects `==` on it) nor pass it to a
        /// predicate (it has no `Model`). `expect`'s message is one.
        #[thrust::def::no_model]
        pub struct NoModel;

        /// The model a contract gives a trait object (`dyn Tr`): opaque, so all trait objects
        /// have one model, which a specification can neither compare nor read.
        #[thrust::def::dyn_model]
        #[thrust::def::no_model]
        pub struct Dyn;

        impl super::Model for Dyn {
            type Ty = Dyn;
        }

        /// Models denoting a mathematical integer.
        ///
        /// Arithmetic and comparison mix these freely: the model of an unsigned integer
        /// denotes the same mathematical integers as [`Int`], only non-negative ones.
        pub trait Integer {}

        impl Integer for Int {}
        impl Integer for UInt {}

        /// Models usable as an index into `Array<I, _>`.
        pub trait IndexModel<I: ?Sized> {}

        impl<I: ?Sized> IndexModel<I> for I {}
        impl IndexModel<Int> for UInt {}
        impl IndexModel<UInt> for Int {}

        macro_rules! integer_model_ops {
            ($M:ty) => {
                impl<T> PartialEq<T> for $M where T: super::Model, T::Ty: Integer {
                    #[thrust::def::model_operation]
                    fn eq(&self, _other: &T) -> bool {
                        unimplemented!()
                    }
                }

                impl<T> PartialOrd<T> for $M where T: super::Model, T::Ty: Integer {
                    #[thrust::def::model_operation]
                    fn partial_cmp(&self, _other: &T) -> Option<std::cmp::Ordering> {
                        unimplemented!()
                    }
                }

                impl<T> std::ops::Add<T> for $M where T: super::Model, T::Ty: Integer {
                    type Output = Self;

                    #[thrust::def::model_operation]
                    fn add(self, _rhs: T) -> Self::Output {
                        unimplemented!()
                    }
                }

                impl<T> std::ops::Sub<T> for $M where T: super::Model, T::Ty: Integer {
                    type Output = Self;

                    #[thrust::def::model_operation]
                    fn sub(self, _rhs: T) -> Self::Output {
                        unimplemented!()
                    }
                }

                impl<T> std::ops::Mul<T> for $M where T: super::Model, T::Ty: Integer {
                    type Output = Self;

                    #[thrust::def::model_operation]
                    fn mul(self, _rhs: T) -> Self::Output {
                        unimplemented!()
                    }
                }

                impl<T> std::ops::Div<T> for $M where T: super::Model, T::Ty: Integer {
                    type Output = Self;

                    #[thrust::def::model_operation]
                    fn div(self, _rhs: T) -> Self::Output {
                        unimplemented!()
                    }
                }

                impl<T> std::ops::Rem<T> for $M where T: super::Model, T::Ty: Integer {
                    type Output = Self;

                    #[thrust::def::model_operation]
                    fn rem(self, _rhs: T) -> Self::Output {
                        unimplemented!()
                    }
                }

                impl std::ops::Neg for $M {
                    type Output = Int;

                    #[thrust::def::model_operation]
                    fn neg(self) -> Self::Output {
                        unimplemented!()
                    }
                }
            };
        }

        #[thrust::def::int_model]
        pub struct Int;

        #[thrust::def::uint_model]
        pub struct UInt;

        integer_model_ops!(Int);
        integer_model_ops!(UInt);

        /// The model of an unsigned integer of `BITS` bits: the same mathematical integers as
        /// [`UInt`], below `2^BITS`. With `THRUST_CHECK_OVERFLOW` set (`cfg(thrust_check_overflow)`), it is
        /// the model of each `BITS`-bit unsigned type, so the model of `Vec<u64>` is
        /// `Seq<UIntN<64>>`; Thrust then assumes the bound of every such value (each element of
        /// such a sequence) and checks it where a value of another type enters. Unset, those
        /// models are [`UInt`]. Arithmetic on it is unbounded, as on [`UInt`]: a
        /// term of a specification is not assumed in range, only a value is.
        #[thrust::def::uint_n_model]
        pub struct UIntN<const BITS: usize>;

        impl UInt {
            /// The same integer as a model of `BITS` bits, where a specification passes a
            /// [`UInt`] (such as a `Seq::len`) to a parameter of a model of a Rust unsigned type.
            /// A term is not assumed in the range of its type, so this states nothing.
            #[allow(dead_code)]
            #[thrust::def::uint_to_uint_n]
            #[thrust::def::model_operation]
            pub fn to_uint_n<const BITS: usize>(self) -> UIntN<BITS> {
                unimplemented!()
            }
        }

        impl<const BITS: usize> UIntN<BITS> {
            /// The same integer as a [`UInt`].
            #[allow(dead_code)]
            #[thrust::def::uint_n_to_uint]
            #[thrust::def::model_operation]
            pub fn to_uint(self) -> UInt {
                unimplemented!()
            }
        }

        impl<const BITS: usize> Integer for UIntN<BITS> {}
        impl<const BITS: usize> IndexModel<Int> for UIntN<BITS> {}
        impl<const BITS: usize> IndexModel<UInt> for UIntN<BITS> {}

        /// The model of a signed integer of `BITS` bits: the same mathematical integers as
        /// [`Int`], in `[-2^(BITS-1), 2^(BITS-1))`. With `THRUST_CHECK_OVERFLOW` set
        /// (`cfg(thrust_check_overflow)`), it is the model of each `BITS`-bit signed type, as
        /// [`UIntN`] is of the unsigned ones; unset, those models are [`Int`].
        #[thrust::def::int_n_model]
        pub struct IntN<const BITS: usize>;

        impl Int {
            /// The same integer as a model of `BITS` bits, as [`UInt::to_uint_n`].
            #[allow(dead_code)]
            #[thrust::def::int_to_int_n]
            #[thrust::def::model_operation]
            pub fn to_int_n<const BITS: usize>(self) -> IntN<BITS> {
                unimplemented!()
            }
        }

        impl<const BITS: usize> IntN<BITS> {
            /// The same integer as an [`Int`].
            #[allow(dead_code)]
            #[thrust::def::int_n_to_int]
            #[thrust::def::model_operation]
            pub fn to_int(self) -> Int {
                unimplemented!()
            }
        }

        impl<const BITS: usize> Integer for IntN<BITS> {}
        impl<const BITS: usize> IndexModel<Int> for IntN<BITS> {}
        impl<const BITS: usize> IndexModel<UInt> for IntN<BITS> {}

        impl<const BITS: usize> std::ops::Neg for IntN<BITS> {
            type Output = Self;

            #[thrust::def::model_operation]
            fn neg(self) -> Self::Output {
                unimplemented!()
            }
        }

        // Arithmetic and comparison of a model with a width, against any integer model, as
        // `integer_model_ops!` for `Int` and `UInt`.
        macro_rules! width_model_ops {
            ($N:ident) => {
                width_model_ops!(@op $N, Add add, Sub sub, Mul mul, Div div, Rem rem);

                impl<T, const BITS: usize> PartialEq<T> for $N<BITS>
                where
                    T: super::Model,
                    T::Ty: Integer,
                {
                    #[thrust::def::model_operation]
                    fn eq(&self, _other: &T) -> bool {
                        unimplemented!()
                    }
                }

                impl<T, const BITS: usize> PartialOrd<T> for $N<BITS>
                where
                    T: super::Model,
                    T::Ty: Integer,
                {
                    #[thrust::def::model_operation]
                    fn partial_cmp(&self, _other: &T) -> Option<std::cmp::Ordering> {
                        unimplemented!()
                    }
                }
            };
            (@op $N:ident, $($Op:ident $op:ident),*) => {
                $(
                    impl<T, const BITS: usize> std::ops::$Op<T> for $N<BITS>
                    where
                        T: super::Model,
                        T::Ty: Integer,
                    {
                        type Output = Self;

                        #[thrust::def::model_operation]
                        fn $op(self, _rhs: T) -> Self::Output {
                            unimplemented!()
                        }
                    }
                )*
            };
        }

        width_model_ops!(UIntN);
        width_model_ops!(IntN);

        /// An SMT-LIB bit-vector of `WIDTH` bits. `SIGNED` selects the signed or unsigned variant
        /// of the operations that have both.
        #[thrust::def::bit_vec_model]
        pub struct BitVec<const WIDTH: usize, const SIGNED: bool>;

        impl<const WIDTH: usize, const SIGNED: bool> BitVec<WIDTH, SIGNED> {
            #[allow(dead_code)]
            #[thrust::def::bit_vec_from_int]
            #[thrust::def::model_operation]
            pub fn from_int<U>(_n: U) -> Self where U: super::Model, U::Ty: Integer {
                unimplemented!()
            }

            #[allow(dead_code)]
            #[thrust::def::bit_vec_to_int]
            #[thrust::def::model_operation]
            pub fn to_int(self) -> Int {
                unimplemented!()
            }
        }

        impl<const WIDTH: usize, const SIGNED: bool> PartialEq for BitVec<WIDTH, SIGNED> {
            #[thrust::def::model_operation]
            fn eq(&self, _other: &Self) -> bool {
                unimplemented!()
            }
        }

        impl<const WIDTH: usize, const SIGNED: bool> PartialOrd for BitVec<WIDTH, SIGNED> {
            #[thrust::def::model_operation]
            fn partial_cmp(&self, _other: &Self) -> Option<std::cmp::Ordering> {
                unimplemented!()
            }
        }

        macro_rules! bit_vec_binary_op {
            ($Trait:ident, $method:ident) => {
                impl<const WIDTH: usize, const SIGNED: bool> std::ops::$Trait
                    for BitVec<WIDTH, SIGNED>
                {
                    type Output = Self;

                    #[thrust::def::model_operation]
                    fn $method(self, _rhs: Self) -> Self::Output {
                        unimplemented!()
                    }
                }
            };
        }

        bit_vec_binary_op!(Add, add);
        bit_vec_binary_op!(Sub, sub);
        bit_vec_binary_op!(Mul, mul);
        bit_vec_binary_op!(BitAnd, bitand);
        bit_vec_binary_op!(BitOr, bitor);
        bit_vec_binary_op!(BitXor, bitxor);
        bit_vec_binary_op!(Shl, shl);
        bit_vec_binary_op!(Shr, shr);

        impl<const WIDTH: usize, const SIGNED: bool> std::ops::Not for BitVec<WIDTH, SIGNED> {
            type Output = Self;

            #[thrust::def::model_operation]
            fn not(self) -> Self::Output {
                unimplemented!()
            }
        }

        impl<const WIDTH: usize, const SIGNED: bool> std::ops::Neg for BitVec<WIDTH, SIGNED> {
            type Output = Self;

            #[thrust::def::model_operation]
            fn neg(self) -> Self::Output {
                unimplemented!()
            }
        }

        #[thrust::def::mut_model]
        pub struct Mut<T: ?Sized>(PhantomData<T>);

        impl<T> Mut<T> {
            #[allow(dead_code)]
            #[thrust::def::mut_new]
            #[thrust::def::model_operation]
            pub fn new(_a: T, _b: T) -> Self {
                unimplemented!()
            }
        }

        impl<T, U> PartialEq<U> for Mut<T> where U: super::Model<Ty = Self> {
            #[thrust::def::model_operation]
            fn eq(&self, _other: &U) -> bool {
                unimplemented!()
            }
        }

        impl<T> std::ops::Deref for Mut<T> {
            type Target = T;

            #[thrust::def::model_operation]
            fn deref(&self) -> &Self::Target {
                unimplemented!()
            }
        }

        impl<T> std::ops::Not for Mut<T> {
            type Output = T;

            #[thrust::def::model_operation]
            fn not(self) -> Self::Output {
                unimplemented!()
            }
        }

        /// The final value of a borrow that a model keeps apart from the current one, read by `!`
        /// as that of a [`Mut`]. In the logic it is that value itself. A model that keeps it as a
        /// plain `T` instead hides from the check of `ghost!` that it is a final value.
        #[thrust::def::final_model]
        pub struct Final<T: ?Sized>(PhantomData<T>);

        impl<T, U> PartialEq<U> for Final<T> where U: super::Model<Ty = Self> {
            #[thrust::def::model_operation]
            fn eq(&self, _other: &U) -> bool {
                unimplemented!()
            }
        }

        impl<T> std::ops::Not for Final<T> {
            type Output = T;

            #[thrust::def::model_operation]
            fn not(self) -> Self::Output {
                unimplemented!()
            }
        }

        #[thrust::def::box_model]
        pub struct Box<T: ?Sized>(PhantomData<T>);

        impl<T> Box<T> {
            #[allow(dead_code)]
            #[thrust::def::box_new]
            #[thrust::def::model_operation]
            pub fn new(_x: T) -> Self {
                unimplemented!()
            }
        }

        impl<T, U> PartialEq<U> for Box<T> where U: super::Model<Ty = Self> {
            #[thrust::def::model_operation]
            fn eq(&self, _other: &U) -> bool {
                unimplemented!()
            }
        }

        impl<T> std::ops::Deref for Box<T> {
            type Target = T;

            #[thrust::def::model_operation]
            fn deref(&self) -> &Self::Target {
                unimplemented!()
            }
        }

        #[thrust::def::array_model]
        pub struct Array<I: ?Sized, T: ?Sized>(PhantomData<I>, PhantomData<T>);

        impl<I, T, U> PartialEq<U> for Array<I, T> where U: super::Model<Ty = Self> {
            #[thrust::def::model_operation]
            fn eq(&self, _other: &U) -> bool {
                unimplemented!()
            }
        }

        impl<I, T, U> std::ops::Index<U> for Array<I, T> where U: super::Model, U::Ty: IndexModel<I> {
            type Output = T;

            #[thrust::def::model_operation]
            fn index(&self, _index: U) -> &Self::Output {
                unimplemented!()
            }
        }

        impl<I, T> Array<I, T> {
            #[allow(dead_code)]
            #[thrust::def::array_store]
            #[thrust::def::model_operation]
            pub fn store<U>(&self, _index: U, _value: T) -> Self
                where U: super::Model, U::Ty: IndexModel<I>
            {
                unimplemented!()
            }

            /// The array whose element at each index `i` is `f(i)` (SMT-LIB's `lambda`).
            #[allow(dead_code)]
            #[thrust::def::array_from_fn]
            #[thrust::def::model_operation]
            pub fn from_fn<F: Fn(I) -> T>(_f: F) -> Self {
                unimplemented!()
            }
        }

        #[thrust::def::closure_model]
        pub struct Closure<T: ?Sized>(PhantomData<T>);

        /// What `proof_assert!` and `assume!` instantiate the type parameter of a closure local
        /// named `|f: _|` with, where the closure's type cannot be written. The analyzer
        /// replaces it with the type of the local.
        pub struct LocalType;

        impl<T: ?Sized> PartialEq for Closure<T> {
            #[thrust::def::model_operation]
            fn eq(&self, _other: &Self) -> bool {
                unimplemented!()
            }
        }

        /// Refers to the precondition of a closure in a specification.
        ///
        /// Prefer the `thrust_macros::pre!(f(x))` surface syntax, which desugars to this; the
        /// `args` here is the tuple of logical arguments (`(x,)` for one argument, `()` for none).
        #[allow(dead_code)]
        #[thrust::def::closure_precondition]
        #[thrust::def::model_operation]
        pub fn closure_precondition<F, Args>(_f: F, _args: Args) -> bool {
            unimplemented!()
        }

        /// Refers to the postcondition of a closure in a specification, relating the
        /// logical arguments `args` to the closure's `result`.
        ///
        /// Prefer the `thrust_macros::post!(f(x), r)` surface syntax, which desugars to this.
        #[allow(dead_code)]
        #[thrust::def::closure_postcondition]
        #[thrust::def::model_operation]
        pub fn closure_postcondition<F, Args, R>(_f: F, _args: Args, _result: R) -> bool {
            unimplemented!()
        }

        /// Relates two states of an `FnMut` closure: Creusot's `FnMutExt::hist_inv` (formerly
        /// `hist_inv`). Reflexive, transitive, and implied by every call's postcondition between
        /// the states before and after the call; at a concrete closure, the captures taken by
        /// `&mut` keep their final values and those taken by `&` their values.
        ///
        /// Prefer the `thrust_macros::hist_inv!(f, g)` surface syntax, which desugars to this.
        #[allow(dead_code)]
        #[thrust::def::closure_hist_inv]
        #[thrust::def::model_operation]
        pub fn closure_hist_inv<F>(_f: F, _g: F) -> bool {
            unimplemented!()
        }

        /// The integer `n` as the integer model `M`. `#[thrust_macros::logic]` writes an integer
        /// literal the function returns as this, so that it takes the model of the result type.
        #[allow(dead_code)]
        #[thrust::def::int_lit]
        #[thrust::def::model_operation]
        pub fn int_lit<M: Integer>(_n: i128) -> M {
            unimplemented!()
        }

        #[thrust::def::seq_model]
        pub struct Seq<T: ?Sized>(PhantomData<T>);

        impl<T, U> PartialEq<U> for Seq<T> where U: super::Model<Ty = Self> {
            #[thrust::def::model_operation]
            fn eq(&self, _other: &U) -> bool {
                unimplemented!()
            }
        }

        impl<T, U> std::ops::Index<U> for Seq<T> where U: super::Model, U::Ty: Integer {
            type Output = T;

            #[thrust::def::model_operation]
            fn index(&self, _index: U) -> &Self::Output {
                unimplemented!()
            }
        }

        impl<T> Seq<T> {
            #[allow(dead_code)]
            #[thrust::def::seq_empty]
            #[thrust::def::model_operation]
            pub fn empty() -> Self {
                unimplemented!()
            }

            #[allow(dead_code)]
            #[thrust::def::seq_singleton]
            #[thrust::def::model_operation]
            pub fn singleton(_x: T) -> Self {
                unimplemented!()
            }

            // With `THRUST_CHECK_OVERFLOW` the length has the type of a `usize` model, so that it is
            // passed where a specification takes a `usize`; a term is not assumed in the range of
            // its type, so this states nothing.
            #[allow(dead_code)]
            #[cfg(not(thrust_check_overflow))]
            #[thrust::def::seq_len]
            #[thrust::def::model_operation]
            pub fn len(&self) -> UInt {
                unimplemented!()
            }

            #[allow(dead_code)]
            #[cfg(thrust_check_overflow)]
            #[thrust::def::seq_len]
            #[thrust::def::model_operation]
            pub fn len(&self) -> UIntN<64> {
                unimplemented!()
            }

            #[allow(dead_code)]
            #[thrust::def::seq_push]
            #[thrust::def::model_operation]
            pub fn push(self, _x: T) -> Self {
                unimplemented!()
            }

            /// Returns `self` with the element at `index` replaced by `value`.
            ///
            /// The result is unspecified when `index` is out of range.
            #[allow(dead_code)]
            #[thrust::def::seq_store]
            #[thrust::def::model_operation]
            pub fn store<U>(self, _index: U, _value: T) -> Self
            where
                U: super::Model, U::Ty: Integer,
            {
                unimplemented!()
            }

            #[allow(dead_code)]
            #[thrust::def::seq_subsequence]
            #[thrust::def::model_operation]
            pub fn subsequence<U, V>(self, _start: U, _end: V) -> Self
            where
                U: super::Model, U::Ty: Integer,
                V: super::Model, V::Ty: Integer,
            {
                unimplemented!()
            }

            #[allow(dead_code)]
            #[thrust::def::seq_concat]
            #[thrust::def::model_operation]
            pub fn concat(self, _other: Self) -> Self {
                unimplemented!()
            }
        }
    }

    impl<T: ?Sized> Model for model::Seq<T> {
        type Ty = model::Seq<T>;
    }

    impl Model for model::Int {
        type Ty = model::Int;
    }

    impl Model for model::UInt {
        type Ty = model::UInt;
    }

    impl<const BITS: usize> Model for model::UIntN<BITS> {
        type Ty = model::UIntN<BITS>;
    }

    impl<const BITS: usize> Model for model::IntN<BITS> {
        type Ty = model::IntN<BITS>;
    }

    impl<const WIDTH: usize, const SIGNED: bool> Model for model::BitVec<WIDTH, SIGNED> {
        type Ty = model::BitVec<WIDTH, SIGNED>;
    }

    macro_rules! model_arith {
        ($T:ty, $M:ty) => {
            impl PartialEq<$M> for $T {
                #[thrust::def::model_operation]
                fn eq(&self, _other: &$M) -> bool {
                    unimplemented!()
                }
            }

            impl PartialOrd<$M> for $T {
                #[thrust::def::model_operation]
                fn partial_cmp(&self, _other: &$M) -> Option<std::cmp::Ordering> {
                    unimplemented!()
                }
            }

            impl std::ops::Add<$M> for $T {
                type Output = $M;

                #[thrust::def::model_operation]
                fn add(self, _rhs: $M) -> Self::Output {
                    unimplemented!()
                }
            }

            impl std::ops::Sub<$M> for $T {
                type Output = $M;

                #[thrust::def::model_operation]
                fn sub(self, _rhs: $M) -> Self::Output {
                    unimplemented!()
                }
            }

            impl std::ops::Mul<$M> for $T {
                type Output = $M;

                #[thrust::def::model_operation]
                fn mul(self, _rhs: $M) -> Self::Output {
                    unimplemented!()
                }
            }

            impl std::ops::Div<$M> for $T {
                type Output = $M;

                #[thrust::def::model_operation]
                fn div(self, _rhs: $M) -> Self::Output {
                    unimplemented!()
                }
            }

            impl std::ops::Rem<$M> for $T {
                type Output = $M;

                #[thrust::def::model_operation]
                fn rem(self, _rhs: $M) -> Self::Output {
                    unimplemented!()
                }
            }
        };
    }

    macro_rules! integer_model {
        ($T:ty, $M:ty) => {
            impl Model for $T {
                type Ty = $M;
            }

            model_arith!($T, model::Int);
            model_arith!($T, model::UInt);
            model_arith_n!($T);
        };
    }

    // `x op n` of a Rust integer `x` and an `n` of a model with a width (`UIntN`, `IntN`), as
    // `model_arith!` for `Int` and `UInt`.
    macro_rules! model_arith_n {
        (@model $T:ty, $N:ident) => {
            impl<const BITS: usize> PartialEq<model::$N<BITS>> for $T {
                #[thrust::def::model_operation]
                fn eq(&self, _other: &model::$N<BITS>) -> bool {
                    unimplemented!()
                }
            }

            impl<const BITS: usize> PartialOrd<model::$N<BITS>> for $T {
                #[thrust::def::model_operation]
                fn partial_cmp(&self, _other: &model::$N<BITS>) -> Option<std::cmp::Ordering> {
                    unimplemented!()
                }
            }

            model_arith_n!(@op $T, $N, Add add, Sub sub, Mul mul, Div div, Rem rem);
        };
        (@op $T:ty, $N:ident, $($Op:ident $op:ident),*) => {
            $(
                impl<const BITS: usize> std::ops::$Op<model::$N<BITS>> for $T {
                    type Output = model::$N<BITS>;

                    #[thrust::def::model_operation]
                    fn $op(self, _rhs: model::$N<BITS>) -> Self::Output {
                        unimplemented!()
                    }
                }
            )*
        };
        ($T:ty) => {
            model_arith_n!(@model $T, UIntN);
            model_arith_n!(@model $T, IntN);
        };
    }

    #[cfg(not(thrust_check_overflow))]
    integer_model!(isize, model::Int);
    #[cfg(thrust_check_overflow)]
    integer_model!(isize, model::IntN<64>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(i32, model::Int);
    #[cfg(thrust_check_overflow)]
    integer_model!(i32, model::IntN<32>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(i64, model::Int);
    #[cfg(thrust_check_overflow)]
    integer_model!(i64, model::IntN<64>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(usize, model::UInt);
    #[cfg(thrust_check_overflow)]
    integer_model!(usize, model::UIntN<64>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(u32, model::UInt);
    #[cfg(thrust_check_overflow)]
    integer_model!(u32, model::UIntN<32>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(u64, model::UInt);
    #[cfg(thrust_check_overflow)]
    integer_model!(u64, model::UIntN<64>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(i8, model::Int);
    #[cfg(thrust_check_overflow)]
    integer_model!(i8, model::IntN<8>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(i16, model::Int);
    #[cfg(thrust_check_overflow)]
    integer_model!(i16, model::IntN<16>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(i128, model::Int);
    #[cfg(thrust_check_overflow)]
    integer_model!(i128, model::IntN<128>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(u8, model::UInt);
    #[cfg(thrust_check_overflow)]
    integer_model!(u8, model::UIntN<8>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(u16, model::UInt);
    #[cfg(thrust_check_overflow)]
    integer_model!(u16, model::UIntN<16>);
    #[cfg(not(thrust_check_overflow))]
    integer_model!(u128, model::UInt);
    #[cfg(thrust_check_overflow)]
    integer_model!(u128, model::UIntN<128>);

    impl Model for bool {
        type Ty = bool;
    }

    impl Model for char {
        type Ty = char;
    }

    impl Model for std::cmp::Ordering {
        type Ty = std::cmp::Ordering;
    }

    impl<T: ?Sized> Model for model::Closure<T> {
        type Ty = model::Closure<T>;
    }

    macro_rules! impl_tuple_model {
        ($($T:ident),*) => {
            impl<$($T),*> Model for ($($T,)*) where $($T: Model),* {
                type Ty = ($(<$T as Model>::Ty,)*);
            }
        };
    }

    impl_tuple_model!();
    impl_tuple_model!(T0);
    impl_tuple_model!(T0, T1);
    impl_tuple_model!(T0, T1, T2);
    impl_tuple_model!(T0, T1, T2, T3);
    impl_tuple_model!(T0, T1, T2, T3, T4);
    impl_tuple_model!(T0, T1, T2, T3, T4, T5);
    impl_tuple_model!(T0, T1, T2, T3, T4, T5, T6);
    impl_tuple_model!(T0, T1, T2, T3, T4, T5, T6, T7);
    impl_tuple_model!(T0, T1, T2, T3, T4, T5, T6, T7, T8);
    impl_tuple_model!(T0, T1, T2, T3, T4, T5, T6, T7, T8, T9);

    impl<'a, T: ?Sized> Model for &'a mut T where T: Model {
        type Ty = model::Mut<<T as Model>::Ty>;
    }

    impl<T: ?Sized> Model for model::Mut<T> {
        type Ty = model::Mut<T>;
    }

    impl<T: ?Sized> Model for model::Final<T> {
        type Ty = model::Final<T>;
    }

    impl<'a, T: ?Sized> Model for &'a T where T: Model {
        type Ty = &'a <T as Model>::Ty;
    }

    impl<T: ?Sized> Model for Box<T> where T: Model {
        type Ty = model::Box<<T as Model>::Ty>;
    }

    impl<T: ?Sized> Model for model::Box<T> {
        type Ty = model::Box<T>;
    }

    impl<I: ?Sized, T: ?Sized> Model for model::Array<I, T> {
        type Ty = model::Array<I, T>;
    }

    impl<T> Model for Vec<T> where T: Model {
        type Ty = model::Seq<<T as Model>::Ty>;
    }

    impl<T> Model for [T] where T: Model {
        type Ty = model::Seq<<T as Model>::Ty>;
    }

    // NOTE: basic_block::Analyzer depends on the structure of array model
    impl<T: Model, const N: usize> Model for [T; N] {
        type Ty = model::Seq<<T as Model>::Ty>;
    }

    // An iterator over a contiguous sequence is a `(base, cursor)` pair: the sequence it was
    // made from, and the position of the element the next `next` returns. The alternative --
    // the sequence of items still to come -- would shift the whole sequence on every step, and
    // carry the universal quantifier that describes the shift into every loop invariant.
    //
    // None of the three has a field that survives translation, so, unlike `Vec` and `[T]`, they
    // are not merely better served by a model than by their fields: they cannot be traversed at
    // any element type at all. The refinement type builder knows all three by name for that
    // reason.

    impl<'a, T> Model for core::slice::Iter<'a, T> where T: Model {
        type Ty = (model::Seq<<T as Model>::Ty>, model::Int);
    }

    // The two halves of the `&mut [T]` the iterator was made from, kept apart, and the cursor.
    // The final value of every element is already fixed here; `next` hands out the element at
    // the cursor as the `Mut` pair of the two sequences at that position. They are not a `Mut`
    // themselves: the pair belongs to the caller's reference, and a `Mut` in the model of a
    // local is resolved when that local dies.
    impl<'a, T> Model for core::slice::IterMut<'a, T> where T: Model {
        type Ty = (
            model::Seq<<T as Model>::Ty>,
            model::Final<model::Seq<<T as Model>::Ty>>,
            model::Int,
        );
    }

    impl<T> Model for std::vec::IntoIter<T> where T: Model {
        type Ty = (model::Seq<<T as Model>::Ty>, model::Int);
    }

    // The iterator it wraps and the number of items handed out. It has the shape of the struct,
    // so the refinement type builder needs no special case.
    impl<I> Model for core::iter::Enumerate<I> where I: Model {
        #[cfg(not(thrust_check_overflow))]
        type Ty = (<I as Model>::Ty, model::UInt);
        #[cfg(thrust_check_overflow)]
        type Ty = (<I as Model>::Ty, model::UIntN<64>);
    }

    // The two iterators it wraps, in the order of the arguments to `zip`.
    impl<A, B> Model for core::iter::Zip<A, B> where A: Model, B: Model {
        type Ty = (<A as Model>::Ty, <B as Model>::Ty);
    }

    // The iterator it wraps and the number of items still to skip (`Skip`) or to hand out
    // (`Take`): the fields of the struct.
    impl<I> Model for core::iter::Skip<I> where I: Model {
        #[cfg(not(thrust_check_overflow))]
        type Ty = (<I as Model>::Ty, model::UInt);
        #[cfg(thrust_check_overflow)]
        type Ty = (<I as Model>::Ty, model::UIntN<64>);
    }

    impl<I> Model for core::iter::Take<I> where I: Model {
        #[cfg(not(thrust_check_overflow))]
        type Ty = (<I as Model>::Ty, model::UInt);
        #[cfg(thrust_check_overflow)]
        type Ty = (<I as Model>::Ty, model::UIntN<64>);
    }

    // `Cloned` and `Copied` hold only the iterator they wrap.
    impl<I> Model for core::iter::Cloned<I> where I: Model {
        type Ty = <I as Model>::Ty;
    }

    impl<I> Model for core::iter::Copied<I> where I: Model {
        type Ty = <I as Model>::Ty;
    }

    // The iterator it wraps and the predicate's state.
    impl<I, P> Model for core::iter::Filter<I, P> where I: Model {
        type Ty = (<I as Model>::Ty, model::Closure<P>);
    }

    // The two iterators, the first `None` once it has completed.
    impl<A, B> Model for core::iter::Chain<A, B> where A: Model, B: Model {
        type Ty = (Option<<A as Model>::Ty>, Option<<B as Model>::Ty>);
    }

    impl<T> Model for Option<T> where T: Model {
        type Ty = Option<<T as Model>::Ty>;
    }

    // The item still to come, as Creusot's view of `option::IntoIter`.
    impl<T> Model for core::option::IntoIter<T> where T: Model {
        type Ty = Option<<T as Model>::Ty>;
    }

    // The iterator it maps and the closure's state, as Creusot's `Map` (creusot-std/src/std/iter/
    // map.rs); it has the shape of the struct.
    impl<I, F> Model for core::iter::Map<I, F> where I: Model {
        type Ty = (<I as Model>::Ty, model::Closure<F>);
    }

    impl<T, E> Model for Result<T, E> where T: Model, E: Model {
        type Ty = Result<<T as Model>::Ty, <E as Model>::Ty>;
    }

    // A datatype without constructors is not accepted by the solver, so `Infallible` is modelled
    // by a type with one value; the model may hold more values than the type does.
    impl Model for core::convert::Infallible {
        type Ty = ();
    }

    impl Model for core::num::TryFromIntError {
        type Ty = ();
    }

    impl<B, C> Model for core::ops::ControlFlow<B, C> where B: Model, C: Model {
        type Ty = core::ops::ControlFlow<<B as Model>::Ty, <C as Model>::Ty>;
    }

    impl<Idx> Model for core::ops::Range<Idx> where Idx: Model {
        type Ty = core::ops::Range<<Idx as Model>::Ty>;
    }

    impl<Idx> Model for core::ops::RangeFrom<Idx> where Idx: Model {
        type Ty = core::ops::RangeFrom<<Idx as Model>::Ty>;
    }

    impl<Idx> Model for core::ops::RangeTo<Idx> where Idx: Model {
        type Ty = core::ops::RangeTo<<Idx as Model>::Ty>;
    }

    impl<Idx> Model for core::ops::RangeToInclusive<Idx> where Idx: Model {
        type Ty = core::ops::RangeToInclusive<<Idx as Model>::Ty>;
    }

    // The fields `start`, `end` and `exhausted`, which are private to core, so a tuple rather
    // than the struct.
    impl<Idx> Model for core::ops::RangeInclusive<Idx> where Idx: Model {
        type Ty = (<Idx as Model>::Ty, <Idx as Model>::Ty, bool);
    }

    // `Rev` holds only the iterator it wraps.
    impl<I> Model for core::iter::Rev<I> where I: Model {
        type Ty = <I as Model>::Ty;
    }

    impl Model for core::ops::RangeFull {
        type Ty = core::ops::RangeFull;
    }

    #[allow(dead_code)]
    #[thrust::def::exists]
    #[thrust::def::model_operation]
    pub fn exists<T>(_x: T) -> bool {
        unimplemented!()
    }

    #[allow(dead_code)]
    #[thrust::def::forall]
    #[thrust::def::model_operation]
    pub fn forall<T>(_x: T) -> bool {
        unimplemented!()
    }

    /// `formula`, an `exists` or a call of a predicate whose body is one, proved by `witness`
    /// where it is a conjunct of a `proof_assert!`: that checks the body at `witness` (a tuple
    /// when the `exists` binds several variables) and assumes `formula`.
    #[allow(dead_code)]
    #[thrust::def::witness]
    #[thrust::def::model_operation]
    pub fn witness<T>(_formula: bool, _witness: T) -> bool {
        unimplemented!()
    }

    #[allow(dead_code)]
    #[thrust::def::implies]
    #[thrust::def::model_operation]
    pub fn implies(_lhs: bool, _rhs: bool) -> bool {
        unimplemented!()
    }

    /// The operands of logical equality, which `==` and `!=` mean in a specification:
    /// `thrust_macros::formula!` writes `a == b` as `log_eq_args(&a, &b).log_eq()`, which holds
    /// when the models of `a` and `b` are equal, and `a != b` as `.log_ne()`. Unlike `==` it needs
    /// no `PartialEq`. Operands whose types [`LogEq`] relates take [`LogEqArgs::log_eq`]; others of
    /// one type reach [`LogEqSameArgs::log_eq`] through `Deref`. Method resolution tries them in
    /// this order and takes the first whose bound may hold, so that the type of an operand still
    /// to be inferred (`2 * s`, `Seq::empty()`) is settled by `LogEq` rather than by equating it
    /// with the other's.
    #[allow(dead_code)]
    #[thrust::def::log_eq_args]
    #[thrust::def::model_operation]
    pub fn log_eq_args<'a, T: ?Sized, U: ?Sized>(_lhs: &'a T, _rhs: &'a U) -> LogEqArgs<'a, T, U> {
        unimplemented!()
    }

    #[doc(hidden)]
    #[allow(dead_code)]
    pub struct LogEqArgs<'a, T: ?Sized, U: ?Sized>(LogEqSameArgs<'a, T, U>);

    #[doc(hidden)]
    #[allow(dead_code)]
    pub struct LogEqSameArgs<'a, T: ?Sized, U: ?Sized>(&'a T, &'a U);

    /// `==` as the formula function of a `ghost!` without a written value type writes it, between
    /// the value, whose type is the type parameter `__ThrustGhostValue` there, and the term. It
    /// asks nothing of the operand types, which the analyzer compares at the types it replaces the
    /// parameter with, as `log_eq` asks of them here (`LogEq`, or one type).
    impl<'a, T: ?Sized, U: ?Sized> LogEqArgs<'a, T, U> {
        #[doc(hidden)]
        #[allow(dead_code)]
        #[thrust::def::model_operation]
        pub fn log_eq_open(self) -> bool {
            unimplemented!()
        }
    }

    impl<'a, T: ?Sized, U: ?Sized> LogEqArgs<'a, T, U> where T: LogEq<U> {
        #[allow(dead_code)]
        #[thrust::def::model_operation]
        pub fn log_eq(self) -> bool {
            unimplemented!()
        }

        #[allow(dead_code)]
        #[thrust::def::model_operation]
        pub fn log_ne(self) -> bool {
            unimplemented!()
        }
    }

    impl<'a, T: ?Sized, U: ?Sized> std::ops::Deref for LogEqArgs<'a, T, U> {
        type Target = LogEqSameArgs<'a, T, U>;

        #[thrust::def::model_operation]
        fn deref(&self) -> &Self::Target {
            &self.0
        }
    }

    impl<'a, T: ?Sized> LogEqSameArgs<'a, T, T> {
        #[allow(dead_code)]
        #[thrust::def::model_operation]
        pub fn log_eq(&self) -> bool {
            unimplemented!()
        }

        #[allow(dead_code)]
        #[thrust::def::model_operation]
        pub fn log_ne(&self) -> bool {
            unimplemented!()
        }
    }

    /// The pairs of operand types [`log_eq_args`] compares besides a type with itself, those the
    /// model types' `PartialEq` impls admit: two integers, a model with a type whose model it is,
    /// and a `Ghost` with a type whose model is its content. A marker trait, so that the impls may
    /// overlap. It has no impl for a type with itself, which would make a comparison with
    /// `Seq::empty()` ambiguous between that impl and `Seq`'s.
    #[marker]
    #[thrust::def::log_eq]
    pub trait LogEq<Rhs: ?Sized> {}

    impl<T: ?Sized, U: ?Sized> LogEq<U> for T
    where
        T: Model,
        U: Model,
        T::Ty: model::Integer,
        U::Ty: model::Integer,
    {
    }

    impl<T: ?Sized, U: ?Sized> LogEq<U> for model::Seq<T> where U: Model<Ty = Self> {}
    impl<T: ?Sized, U: ?Sized> LogEq<U> for model::Mut<T> where U: Model<Ty = Self> {}
    impl<T: ?Sized, U: ?Sized> LogEq<U> for model::Final<T> where U: Model<Ty = Self> {}
    impl<T: ?Sized, U: ?Sized> LogEq<U> for model::Box<T> where U: Model<Ty = Self> {}
    impl<I: ?Sized, T: ?Sized, U: ?Sized> LogEq<U> for model::Array<I, T> where U: Model<Ty = Self> {}
    impl<T: ?Sized, U: ?Sized> LogEq<U> for Ghost<T> where T: Model, U: Model<Ty = <T as Model>::Ty> {}

    /// What a `ghost!` without a written value type instantiates the type parameter of its formula
    /// function (`__ThrustGhostValue`) with at the reference; the analyzer replaces it with the
    /// marker's value type. Nothing else uses it.
    #[doc(hidden)]
    pub struct GhostValuePlaceholder;

    impl Model for GhostValuePlaceholder {
        type Ty = GhostValuePlaceholder;
    }

    #[thrust::def::invariant_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __invariant_marker<F>(_f: F) {
        unimplemented!()
    }

    #[thrust::def::partial_invariant_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __partial_invariant_marker<F>(_f: F) {
        unimplemented!()
    }

    #[doc(hidden)]
    #[thrust::def::assert_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __assert_marker<F>(_f: F) {}

    #[doc(hidden)]
    #[thrust::def::assume_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __assume_marker<F>(_f: F) {}

    /// The branch of a `block_contract!` block: `false` when the program runs, so the block runs
    /// in place. It has no contract: Thrust reads a call of it that a `thrust_macros` expansion
    /// wrote as the branch that calls the function the block is copied into, and rejects any
    /// other use of it (`analyze::block_contract`). The driver turns MIR inlining off and the call
    /// of a function that is not `const` is not folded, so the call stays in the MIR Thrust reads.
    #[doc(hidden)]
    #[thrust::def::block_contract_branch]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __block_contract_branch() -> bool {
        false
    }

    /// The type of `_x`, for `block_contract!`'s check that a parameter's written type is the
    /// variable's (`let _: PhantomData<T> = __type_of(&x);` cannot coerce). Never run.
    #[doc(hidden)]
    #[thrust::def::model_operation]
    pub fn __type_of<T: ?Sized>(_x: &T) -> std::marker::PhantomData<T> {
        std::marker::PhantomData
    }

    /// Proof-only data, introduced by `thrust_macros::ghost!`. In the logic it is its
    /// content, so a specification refers to a `Ghost<T>` as if it were a `T`.
    #[allow(dead_code)]
    #[thrust::def::ghost_model]
    pub struct Ghost<T: ?Sized>(std::marker::PhantomData<T>);

    impl<T: ?Sized> Clone for Ghost<T> {
        #[thrust::def::model_operation]
        fn clone(&self) -> Self {
            *self
        }
    }

    impl<T: ?Sized> Copy for Ghost<T> {}

    // Proof-only data hashes to nothing, so that a struct with a ghost field keeps its derives.
    impl<T: ?Sized> std::hash::Hash for Ghost<T> {
        #[thrust::def::model_operation]
        fn hash<H: std::hash::Hasher>(&self, _state: &mut H) {}
    }

    // TODO: keep this in step with the `ghost_model` arm of `model_adt` in
    // `refine::template`, which resolves a `Ghost<T>` to its content as well.
    //
    // The other `thrust::def::*_model` types are fixed points of `Model` and leave the
    // meaning to `model_adt` alone. This one cannot be: a specification names a ghost value
    // as its content (`s.len()` on a `Ghost<Seq<Int>>`), so the lifted formula function has
    // to receive `<T as Model>::Ty` for the term to type-check.
    impl<T: ?Sized> Model for Ghost<T> where T: Model {
        type Ty = <T as Model>::Ty;
    }

    // A lifted formula function receives a `Ghost<T>` parameter as `<T as Model>::Ty`
    // already, but a `Ghost<T>` field of a struct whose model is the struct itself keeps its
    // surface type. This impl lets a formula use such a field as its content too, for method
    // calls and `*g`; in the logic it is the identity on the content, as the `ghost_model` arm
    // of `model_adt` has it. `Ghost` has no `PartialEq`: a formula's `==` is `log_eq`.
    impl<T: ?Sized> std::ops::Deref for Ghost<T> where T: Model {
        type Target = <T as Model>::Ty;

        #[thrust::def::model_operation]
        fn deref(&self) -> &Self::Target {
            unimplemented!()
        }
    }

    #[doc(hidden)]
    #[thrust::def::ghost_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __ghost_marker<F, T: ?Sized>(_f: F) -> Ghost<T> {
        Ghost(std::marker::PhantomData)
    }

    #[doc(hidden)]
    #[thrust::def::choose_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __choose_marker<F, T: ?Sized>(_f: F) -> Ghost<T> {
        Ghost(std::marker::PhantomData)
    }

    /// The helpers a closure contract that leaves the closure's types to inference passes its
    /// clauses to (`thrust-macros/src/closure.rs`, `inferred_clauses`): `requiresN` and
    /// `ensuresN` take a witness of each of the N argument types (`ensuresN` first of the result
    /// type) and give the clause closure their models through its `Fn` bound. They are called in
    /// dead code only, so they are never run or analyzed as calls.
    #[doc(hidden)]
    pub mod closure_contract {
        use super::Model;
        use std::marker::PhantomData;

        pub fn type_of<A>(_: &A) -> PhantomData<A> {
            PhantomData
        }

        macro_rules! closure_contract_helpers {
            ($requires:ident, $ensures:ident; $($A:ident),*) => {
                pub fn $requires<U, $($A: Model,)* F>($(_: PhantomData<$A>,)* _: F)
                where
                    F: Fn(U, $(<$A as Model>::Ty,)*) -> bool,
                {
                }

                pub fn $ensures<R: Model, U, $($A: Model,)* F>(
                    _: PhantomData<R>,
                    $(_: PhantomData<$A>,)*
                    _: F,
                )
                where
                    F: Fn(<R as Model>::Ty, U, $(<$A as Model>::Ty,)*) -> bool,
                {
                }
            };
        }

        closure_contract_helpers!(requires0, ensures0;);
        closure_contract_helpers!(requires1, ensures1; A0);
        closure_contract_helpers!(requires2, ensures2; A0, A1);
        closure_contract_helpers!(requires3, ensures3; A0, A1, A2);
        closure_contract_helpers!(requires4, ensures4; A0, A1, A2, A3);
        closure_contract_helpers!(requires5, ensures5; A0, A1, A2, A3, A4);
        closure_contract_helpers!(requires6, ensures6; A0, A1, A2, A3, A4, A5);
        closure_contract_helpers!(requires7, ensures7; A0, A1, A2, A3, A4, A5, A6);
        closure_contract_helpers!(requires8, ensures8; A0, A1, A2, A3, A4, A5, A6, A7);
    }

    // The ghost history `thrust_macros::context` gives a `for` loop whose body starts with no
    // invariant (`thrust-macros/src/for_loop.rs`): `iter_old`, the iterator before the loop, and
    // `produced`, the items `next` has returned so far. Creusot's `desugar_for` makes them only for
    // a loop with an `#[invariant]` or `#[variant]` attribute; Thrust makes them for every `for`
    // loop and removes them from the MIR of a loop whose iterator has no `IteratorSpec`
    // (`erase_for_loop_ghosts_without_iterator_spec`), so that it is analyzed as without them.
    // The desugaring cannot write the iterator's type, so a `ghost!` cannot make them: each is made
    // by a marker generic in it, whose arguments give Thrust the type, and which Thrust types as a
    // `ghost!` whose term is the formula function after it, at the marker's generic arguments. The
    // formula names the loop's variables `__thrust_for_iter`, `__thrust_for_produced` and
    // `__thrust_for_item` in the scope of the call, as `for_loop_history` does.

    #[doc(hidden)]
    #[thrust::def::for_loop_iter_old_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __for_loop_iter_old<I>(_iter: &I) -> Ghost<I> {
        Ghost(std::marker::PhantomData)
    }

    #[allow(unused_variables)]
    #[thrust::formula_fn]
    #[thrust::def::for_loop_iter_old]
    pub fn for_loop_iter_old<I: Model>(
        __thrust_ghost_value: <I as Model>::Ty,
        __thrust_for_iter: <I as Model>::Ty,
    ) -> bool {
        log_eq_args(&__thrust_ghost_value, &__thrust_for_iter).log_eq()
    }

    /// The type of `produced`, the ghost sequence of the items a `for` loop's iterator `I` has
    /// returned: its model is the sequence of the items' models, which `I::Item: Model` gives, so
    /// that a loop over an iterator whose items have no model still type-checks.
    pub struct ForLoopProduced<I: ?Sized>(std::marker::PhantomData<I>);

    impl<I: std::iter::Iterator + ?Sized> Model for ForLoopProduced<I>
    where
        I::Item: Model,
    {
        type Ty = model::Seq<<I::Item as Model>::Ty>;
    }

    #[doc(hidden)]
    #[thrust::def::for_loop_produced_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __for_loop_produced<I>(_iter: &I) -> Ghost<ForLoopProduced<I>> {
        Ghost(std::marker::PhantomData)
    }

    #[allow(unused_variables)]
    #[thrust::formula_fn]
    #[thrust::def::for_loop_produced]
    pub fn for_loop_produced<I>(
        __thrust_ghost_value: <Ghost<ForLoopProduced<I>> as Model>::Ty,
    ) -> bool
    where
        I: std::iter::Iterator,
        I::Item: Model,
    {
        log_eq_args(&__thrust_ghost_value, &model::Seq::empty()).log_eq()
    }

    #[doc(hidden)]
    #[thrust::def::for_loop_produced_push_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __for_loop_produced_push<I: std::iter::Iterator>(
        _produced: Ghost<ForLoopProduced<I>>,
        _item: &I::Item,
    ) -> Ghost<ForLoopProduced<I>> {
        Ghost(std::marker::PhantomData)
    }

    #[allow(unused_variables)]
    #[thrust::formula_fn]
    #[thrust::def::for_loop_produced_push]
    pub fn for_loop_produced_push<I>(
        __thrust_ghost_value: <Ghost<ForLoopProduced<I>> as Model>::Ty,
        __thrust_for_produced: <Ghost<ForLoopProduced<I>> as Model>::Ty,
        __thrust_for_item: <I::Item as Model>::Ty,
    ) -> bool
    where
        I: std::iter::Iterator,
        I::Item: Model,
    {
        log_eq_args(&__thrust_ghost_value, &__thrust_for_produced.push(__thrust_for_item)).log_eq()
    }

    /// At the head of the loop, conjoins `for_loop_history` over the loop's ghosts, which are
    /// named `__thrust_for_iter`, `__thrust_for_iter_old` and `__thrust_for_produced` in the scope
    /// of the call, to the invariant Thrust infers there where the iterator implements
    /// `IteratorSpec`.
    #[thrust::def::for_loop_history_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __for_loop_history_marker<I>(
        _iter_old: Ghost<I>,
        _produced: Ghost<ForLoopProduced<I>>,
    ) {
    }

    #[allow(unused_variables)]
    #[thrust::formula_fn]
    #[thrust::def::for_loop_history]
    pub fn for_loop_history<I>(
        __thrust_for_iter: <I as Model>::Ty,
        __thrust_for_iter_old: <Ghost<I> as Model>::Ty,
        __thrust_for_produced: <Ghost<ForLoopProduced<I>> as Model>::Ty,
    ) -> bool
    where
        I: crate::IteratorSpec,
        I::Item: Model,
    {
        <I as crate::IteratorSpec>::inv(__thrust_for_iter)
            && <I as crate::IteratorSpec>::produces(__thrust_for_iter_old, __thrust_for_produced, __thrust_for_iter)
    }

    /// Taken in the analysis and not at run time: the branch in which `use_lemma!` calls a lemma.
    /// Thrust types a call as `true`, as it types `Box::new` by a rule of its own.
    #[doc(hidden)]
    #[thrust::def::proof_branch]
    #[inline(never)]
    pub fn __proof_branch() -> bool {
        false
    }

    /// Taken in the analysis and not at run time: `use_lemma!(forall(|xs| lemma(args)))`, the
    /// contract of the lemma `_f` calls, at every value of its parameters `A`. The bound on `A`
    /// keeps the quantified values to types with a model.
    #[doc(hidden)]
    #[thrust::def::lemma_forall_marker]
    #[thrust::def::model_operation]
    #[inline(never)]
    pub fn __lemma_forall_marker<A: Model, F: FnOnce(A)>(_f: F) {}

    #[allow(dead_code)]
    #[thrust::def::fn_param_wrapper]
    pub struct FnParam<T>(std::marker::PhantomData<T>);

    impl<T> Model for FnParam<T> where T: Model {
        type Ty = FnParam<<T as Model>::Ty>;
    }

    impl<T> FnParam<T> {
        #[allow(dead_code)]
        #[thrust::def::fn_param_at_entry]
        #[thrust::def::model_operation]
        pub fn at_entry(self) -> T {
            unimplemented!()
        }
    }
}

// The target of an extern spec whose std body is safe code: std's function, or under
// `cfg(thrust_std_conformance)` the transcription of that body which a test of
// `tests/ui/pass/std_specs/` defines in `mod std_transcriptions`, and which Thrust then checks
// against the spec as it checks any local target. The transcriptions live in the test rather than
// beside their specs so that a fail twin can break one body while the specs stay the text that is
// injected.
#[cfg(not(thrust_std_conformance))]
macro_rules! thrust_std_target {
    ($std:expr, $transcription:expr) => {
        $std
    };
}

#[cfg(thrust_std_conformance)]
macro_rules! thrust_std_target {
    ($std:expr, $transcription:expr) => {
        $transcription
    };
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == thrust_models::model::Box::new(x))]
fn _extern_spec_box_new<T>(x: T) -> Box<T> where T: thrust_models::Model {
    Box::new(x)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == (x == y))]
fn _extern_spec_box_partialeq_eq<T>(x: &Box<T>, y: &Box<T>) -> bool
  where T: thrust_models::Model + thrust_models::ModelEq + PartialEq
{
    <Box<T> as PartialEq>::eq(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*x == !y && *y == !x)]
fn _extern_spec_std_mem_swap<T>(x: &mut T, y: &mut T) where T: thrust_models::Model {
    std::mem::swap(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(!dest == src && result == *dest)]
fn _extern_spec_std_mem_replace<T>(dest: &mut T, src: T) -> T where T: thrust_models::Model {
    std::mem::replace(dest, src)
}

// `mem::take` of an integer returns its value and leaves the integer's default, 0; the integer
// types are the ones this spec covers.
macro_rules! extern_spec_mem_take_int {
    ($($spec:ident $ty:ty,)*) => {
        $(
            #[thrust::extern_spec_fn]
            #[thrust_macros::requires(true)]
            #[thrust_macros::ensures(result == *dest && !dest == 0)]
            fn $spec(dest: &mut $ty) -> $ty {
                std::mem::take(dest)
            }
        )*
    };
}

extern_spec_mem_take_int! {
    _extern_spec_std_mem_take_u8 u8,
    _extern_spec_std_mem_take_u16 u16,
    _extern_spec_std_mem_take_u32 u32,
    _extern_spec_std_mem_take_u64 u64,
    _extern_spec_std_mem_take_u128 u128,
    _extern_spec_std_mem_take_usize usize,
    _extern_spec_std_mem_take_i8 i8,
    _extern_spec_std_mem_take_i16 i16,
    _extern_spec_std_mem_take_i32 i32,
    _extern_spec_std_mem_take_i64 i64,
    _extern_spec_std_mem_take_i128 i128,
    _extern_spec_std_mem_take_isize isize,
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == (x == y))]
fn _extern_spec_option_partialeq_eq<T>(x: &Option<T>, y: &Option<T>) -> bool
  where T: thrust_models::Model + thrust_models::ModelEq + PartialEq
{
    thrust_std_target!(
        <Option<T> as PartialEq>::eq(x, y),
        crate::std_transcriptions::option_eq(x, y)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(opt != None)]
#[thrust_macros::ensures(Some(result) == opt)]
fn _extern_spec_option_unwrap<T>(opt: Option<T>) -> T where T: thrust_models::Model {
    thrust_std_target!(
        Option::unwrap(opt),
        crate::std_transcriptions::option_unwrap(opt)
    )
}

// `expect` is `unwrap` with a message, as Creusot and Verus specify it; the message, a `&str`,
// has no model and is not named.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(opt != None)]
#[thrust_macros::ensures(Some(result) == opt)]
fn _extern_spec_option_expect<T>(opt: Option<T>, msg: &str) -> T where T: thrust_models::Model {
    thrust_std_target!(
        Option::expect(opt, msg),
        crate::std_transcriptions::option_expect(opt, msg)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (*opt == None && result == true)
    || (*opt != None && result == false)
)]
fn _extern_spec_option_is_none<T>(opt: &Option<T>) -> bool where T: thrust_models::Model {
    Option::is_none(opt)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (*opt == None && result == false)
    || (*opt != None && result == true)
)]
fn _extern_spec_option_is_some<T>(opt: &Option<T>) -> bool where T: thrust_models::Model {
    Option::is_some(opt)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (opt != None && Some(result) == opt)
    || (opt == None && result == default)
)]
fn _extern_spec_option_unwrap_or<T>(opt: Option<T>, default: T) -> T where T: thrust_models::Model {
    thrust_std_target!(
        Option::unwrap_or(opt, default),
        crate::std_transcriptions::option_unwrap_or(opt, default)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    opt == None || thrust_models::exists(|i| opt == Some(i) && thrust_macros::pre!(f(i)))
)]
#[thrust_macros::ensures(
    (opt == None && result == None)
    || thrust_models::exists(|i| thrust_models::exists(|j|
        opt == Some(i) && thrust_macros::post!(f(i), j) && result == Some(j)))
)]
fn _extern_spec_option_map<T, U, F>(opt: Option<T>, f: F) -> Option<U>
where
    T: thrust_models::Model,
    U: thrust_models::Model,
    F: FnOnce(T) -> U,
{
    thrust_std_target!(
        Option::map(opt, f),
        crate::std_transcriptions::option_map(opt, f)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    opt == None || thrust_models::exists(|i| opt == Some(i) && thrust_macros::pre!(f(i)))
)]
#[thrust_macros::ensures(
    (opt == None && result == default)
    || thrust_models::exists(|i| opt == Some(i) && thrust_macros::post!(f(i), result))
)]
fn _extern_spec_option_map_or<T, U, F>(opt: Option<T>, default: U, f: F) -> U
where
    T: thrust_models::Model,
    U: thrust_models::Model,
    F: FnOnce(T) -> U,
{
    thrust_std_target!(
        Option::map_or(opt, default, f),
        crate::std_transcriptions::option_map_or(opt, default, f)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(opt != None || thrust_macros::pre!(f()))]
#[thrust_macros::ensures(
    (opt != None && Some(result) == opt)
    || (opt == None && thrust_macros::post!(f(), result))
)]
fn _extern_spec_option_unwrap_or_else<T, F>(opt: Option<T>, f: F) -> T
where
    T: thrust_models::Model,
    F: FnOnce() -> T,
{
    thrust_std_target!(
        Option::unwrap_or_else(opt, f),
        crate::std_transcriptions::option_unwrap_or_else(opt, f)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (thrust_models::exists(|x| opt == Some(x) && result == Ok(x)))
    || (opt == None && result == Err(err))
)]
fn _extern_spec_option_ok_or<T, E>(opt: Option<T>, err: E) -> Result<T, E>
    where T: thrust_models::Model,
          E: thrust_models::Model,
{
    thrust_std_target!(
        Option::ok_or(opt, err),
        crate::std_transcriptions::option_ok_or(opt, err)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(!opt == None && result == *opt)]
fn _extern_spec_option_take<T>(opt: &mut Option<T>) -> Option<T> where T: thrust_models::Model {
    thrust_std_target!(
        Option::take(opt),
        crate::std_transcriptions::option_take(opt)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(!opt == Some(src) && result == *opt)]
fn _extern_spec_option_replace<T>(opt: &mut Option<T>, src: T) -> Option<T>
    where T: thrust_models::Model
{
    Option::replace(opt, src)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|x| opt == &Some(x) && result == Some(&x))
    || (opt == &None && result == None)
)]
fn _extern_spec_option_as_ref<T>(opt: &Option<T>) -> Option<&T> where T: thrust_models::Model {
    thrust_std_target!(
        Option::as_ref(opt),
        crate::std_transcriptions::option_as_ref(opt)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|x1, x2|
      *opt == Some(x1) &&
      !opt == Some(x2) &&
      result == Some(thrust_models::model::Mut::new(x1, x2))
    )
    || (
      *opt == None &&
      !opt == None &&
      result == None
    )
)]
fn _extern_spec_option_as_mut<T>(opt: &mut Option<T>) -> Option<&mut T>
  where T: thrust_models::Model
{
    Option::as_mut(opt)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == value)]
fn _extern_spec_from_identity<T>(value: T) -> T
    where T: thrust_models::Model,
{
    <T as From<T>>::from(value)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == (x == y))]
fn _extern_spec_result_partialeq_eq<T, E>(x: &Result<T, E>, y: &Result<T, E>) -> bool
  where T: thrust_models::Model + thrust_models::ModelEq + PartialEq,
        E: thrust_models::Model + thrust_models::ModelEq + PartialEq,
{
    <Result<T, E> as PartialEq>::eq(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == (x == y))]
fn _extern_spec_control_flow_partialeq_eq<B, C>(x: &std::ops::ControlFlow<B, C>, y: &std::ops::ControlFlow<B, C>) -> bool
  where B: thrust_models::Model + thrust_models::ModelEq + PartialEq,
        C: thrust_models::Model + thrust_models::ModelEq + PartialEq,
{
    thrust_std_target!(
        <std::ops::ControlFlow<B, C> as PartialEq>::eq(x, y),
        crate::std_transcriptions::control_flow_eq(x, y)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|b| cf == std::ops::ControlFlow::Break(b) && result == Some(b))
    || (thrust_models::exists(|c| cf == std::ops::ControlFlow::Continue(c)) && result == None)
)]
fn _extern_spec_control_flow_break_value<B, C>(cf: std::ops::ControlFlow<B, C>) -> Option<B>
  where B: thrust_models::Model,
        C: thrust_models::Model,
{
    thrust_std_target!(
        <std::ops::ControlFlow<B, C>>::break_value(cf),
        crate::std_transcriptions::control_flow_break_value(cf)
    )
}

// The transcription of `break_value` is the target of its spec under `cfg(thrust_std_conformance)`,
// so a transcription that calls it (`find`'s default body) finds no spec of std's. This copy of the
// contract above is the spec of std's method in that build.
#[cfg(thrust_std_conformance)]
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|b| cf == std::ops::ControlFlow::Break(b) && result == Some(b))
    || (thrust_models::exists(|c| cf == std::ops::ControlFlow::Continue(c)) && result == None)
)]
fn _extern_spec_control_flow_break_value_std<B, C>(cf: std::ops::ControlFlow<B, C>) -> Option<B>
  where B: thrust_models::Model,
        C: thrust_models::Model,
{
    <std::ops::ControlFlow<B, C>>::break_value(cf)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(thrust_models::exists(|x| res == Ok(x)))]
#[thrust_macros::ensures(Ok(result) == res)]
fn _extern_spec_result_unwrap<T, E: std::fmt::Debug>(res: Result<T, E>) -> T
  where T: thrust_models::Model,
        E: thrust_models::Model,
{
    thrust_std_target!(
        Result::unwrap(res),
        crate::std_transcriptions::result_unwrap_transcription::result_unwrap(res)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(thrust_models::exists(|x| res == Ok(x)))]
#[thrust_macros::ensures(Ok(result) == res)]
fn _extern_spec_result_expect<T, E: std::fmt::Debug>(res: Result<T, E>, msg: &str) -> T
  where T: thrust_models::Model,
        E: thrust_models::Model,
{
    Result::expect(res, msg)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(thrust_models::exists(|x| res == Err(x)))]
#[thrust_macros::ensures(Err(result) == res)]
fn _extern_spec_result_unwrap_err<T: std::fmt::Debug, E>(res: Result<T, E>) -> E
  where T: thrust_models::Model,
        E: thrust_models::Model,
{
    Result::unwrap_err(res)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    thrust_models::exists(|x| res == Ok(x))
    || thrust_models::exists(|e| res == Err(e) && thrust_macros::pre!(op(e)))
)]
#[thrust_macros::ensures(
    Ok(result) == res
    || thrust_models::exists(|e| res == Err(e) && thrust_macros::post!(op(e), result))
)]
fn _extern_spec_result_unwrap_or_else<T, E, F>(res: Result<T, E>, op: F) -> T
where
    T: thrust_models::Model,
    E: thrust_models::Model,
    F: FnOnce(E) -> T,
{
    thrust_std_target!(
        Result::unwrap_or_else(res, op),
        crate::std_transcriptions::result_unwrap_or_else(res, op)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|x| res == Ok(x) && result == Some(x))
    || thrust_models::exists(|x| res == Err(x) && result == None)
)]
fn _extern_spec_result_ok<T, E>(res: Result<T, E>) -> Option<T>
  where T: thrust_models::Model,
        E: thrust_models::Model,
{
    thrust_std_target!(
        Result::ok(res),
        crate::std_transcriptions::result_ok(res)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|x| res == Ok(x) && result == None)
    || thrust_models::exists(|x| res == Err(x) && result == Some(x))
)]
fn _extern_spec_result_err<T, E>(res: Result<T, E>) -> Option<E>
  where T: thrust_models::Model,
        E: thrust_models::Model,
{
    Result::err(res)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|x| *res == Ok(x) && result == true)
    || thrust_models::exists(|x| *res == Err(x) && result == false)
)]
fn _extern_spec_result_is_ok<T, E>(res: &Result<T, E>) -> bool
  where T: thrust_models::Model,
        E: thrust_models::Model,
{
    Result::is_ok(res)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    thrust_models::exists(|x| *res == Ok(x) && result == false)
    || thrust_models::exists(|x| *res == Err(x) && result == true)
)]
fn _extern_spec_result_is_err<T, E>(res: &Result<T, E>) -> bool
  where T: thrust_models::Model,
        E: thrust_models::Model,
{
    Result::is_err(res)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(x > <i32>::MIN)]
#[thrust_macros::ensures(result >= 0 && (result == x || result == -x))]
fn _extern_spec_i32_abs(x: i32) -> i32 {
    i32::abs(x)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((x == 0 && result == 0) || (x > 0 && result == 1) || (x < 0 && result == -1))]
fn _extern_spec_i32_signum(x: i32) -> i32 {
    i32::signum(x)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((x <= 0 && result == false) || (x > 0 && result == true))]
fn _extern_spec_i32_is_positive(x: i32) -> bool {
    i32::is_positive(x)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((x < 0 && result == true) || (x >= 0 && result == false))]
fn _extern_spec_i32_is_negative(x: i32) -> bool {
    i32::is_negative(x)
}

// The position of the lowest set bit, 64 for 0, in Creusot's form (creusot-std `src/std/num.rs`,
// `trailing_zeros_logic`): shifted left by `63 - result`, the value has bit 63 alone set, so bit
// `result` is set and the bits below it are clear. The value is read as a 64-bit vector.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result <= 64)]
#[thrust_macros::ensures(
    (result == 64) == (thrust_models::model::BitVec::<64, false>::from_int(x) == thrust_models::model::BitVec::from_int(0))
)]
#[thrust_macros::ensures(
    (result != 64)
        == ((thrust_models::model::BitVec::<64, false>::from_int(x) << thrust_models::model::BitVec::from_int(63 - result))
            == (thrust_models::model::BitVec::<64, false>::from_int(1) << thrust_models::model::BitVec::from_int(63)))
)]
fn _extern_spec_u64_trailing_zeros(x: u64) -> u32 {
    u64::trailing_zeros(x)
}

// Only the bound: no proof yet needs which bits are counted.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result <= 64)]
fn _extern_spec_u64_count_ones(x: u64) -> u32 {
    u64::count_ones(x)
}

// The checked arithmetic of signed integers: `None` exactly when the result leaves the range of
// the type.
macro_rules! int_checked_specs {
    ($T:ty, $checked_add:ident, $checked_sub:ident, $checked_mul:ident) => {
        #[thrust::extern_spec_fn]
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(
            (<$T>::MIN <= x + y && x + y <= <$T>::MAX && result == Some(x + y))
            || ((x + y < <$T>::MIN || x + y > <$T>::MAX) && result == None)
        )]
        fn $checked_add(x: $T, y: $T) -> Option<$T> {
            <$T>::checked_add(x, y)
        }

        #[thrust::extern_spec_fn]
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(
            (<$T>::MIN <= x - y && x - y <= <$T>::MAX && result == Some(x - y))
            || ((x - y < <$T>::MIN || x - y > <$T>::MAX) && result == None)
        )]
        fn $checked_sub(x: $T, y: $T) -> Option<$T> {
            <$T>::checked_sub(x, y)
        }

        #[thrust::extern_spec_fn]
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(
            (<$T>::MIN <= x * y && x * y <= <$T>::MAX && result == Some(x * y))
            || ((x * y < <$T>::MIN || x * y > <$T>::MAX) && result == None)
        )]
        fn $checked_mul(x: $T, y: $T) -> Option<$T> {
            <$T>::checked_mul(x, y)
        }
    };
}

// The checked arithmetic of unsigned integers. The arguments are not negative, so a sum or a
// product can only leave the range above it and a difference only below it.
macro_rules! uint_checked_specs {
    ($T:ty, $checked_add:ident, $checked_sub:ident, $checked_mul:ident) => {
        #[thrust::extern_spec_fn]
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(
            (x + y <= <$T>::MAX && result == Some(x + y)) || (x + y > <$T>::MAX && result == None)
        )]
        fn $checked_add(x: $T, y: $T) -> Option<$T> {
            <$T>::checked_add(x, y)
        }

        #[thrust::extern_spec_fn]
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures((x >= y && result == Some(x - y)) || (x < y && result == None))]
        fn $checked_sub(x: $T, y: $T) -> Option<$T> {
            <$T>::checked_sub(x, y)
        }

        #[thrust::extern_spec_fn]
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(
            (x * y <= <$T>::MAX && result == Some(x * y)) || (x * y > <$T>::MAX && result == None)
        )]
        fn $checked_mul(x: $T, y: $T) -> Option<$T> {
            <$T>::checked_mul(x, y)
        }
    };
}

int_checked_specs!(isize, _extern_spec_isize_checked_add, _extern_spec_isize_checked_sub, _extern_spec_isize_checked_mul);
int_checked_specs!(i8, _extern_spec_i8_checked_add, _extern_spec_i8_checked_sub, _extern_spec_i8_checked_mul);
int_checked_specs!(i16, _extern_spec_i16_checked_add, _extern_spec_i16_checked_sub, _extern_spec_i16_checked_mul);
int_checked_specs!(i32, _extern_spec_i32_checked_add, _extern_spec_i32_checked_sub, _extern_spec_i32_checked_mul);
int_checked_specs!(i64, _extern_spec_i64_checked_add, _extern_spec_i64_checked_sub, _extern_spec_i64_checked_mul);
uint_checked_specs!(usize, _extern_spec_usize_checked_add, _extern_spec_usize_checked_sub, _extern_spec_usize_checked_mul);
uint_checked_specs!(u8, _extern_spec_u8_checked_add, _extern_spec_u8_checked_sub, _extern_spec_u8_checked_mul);
uint_checked_specs!(u16, _extern_spec_u16_checked_add, _extern_spec_u16_checked_sub, _extern_spec_u16_checked_mul);
uint_checked_specs!(u32, _extern_spec_u32_checked_add, _extern_spec_u32_checked_sub, _extern_spec_u32_checked_mul);
uint_checked_specs!(u64, _extern_spec_u64_checked_add, _extern_spec_u64_checked_sub, _extern_spec_u64_checked_mul);

// `div_ceil` is stable on the unsigned integers only.
macro_rules! uint_div_ceil_spec {
    ($T:ty, $div_ceil:ident) => {
        #[thrust::extern_spec_fn]
        #[thrust_macros::requires(y != 0)]
        #[thrust_macros::ensures(
            (x % y == 0 && result == x / y) || (x % y != 0 && result == x / y + 1)
        )]
        fn $div_ceil(x: $T, y: $T) -> $T {
            <$T>::div_ceil(x, y)
        }
    };
}

uint_div_ceil_spec!(usize, _extern_spec_usize_div_ceil);
uint_div_ceil_spec!(u8, _extern_spec_u8_div_ceil);
uint_div_ceil_spec!(u16, _extern_spec_u16_div_ceil);
uint_div_ceil_spec!(u32, _extern_spec_u32_div_ceil);
uint_div_ceil_spec!(u64, _extern_spec_u64_div_ceil);

// `abs_diff` is the distance of the two values, returned in the unsigned type of their width, which
// holds it for every pair, so it requires nothing (as Creusot's `spec_abs_diff!` and Verus's).
macro_rules! int_abs_diff_spec {
    ($T:ty, $U:ty, $abs_diff:ident) => {
        #[thrust::extern_spec_fn]
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(
            (x >= y && result == x - y) || (x < y && result == y - x)
        )]
        fn $abs_diff(x: $T, y: $T) -> $U {
            <$T>::abs_diff(x, y)
        }
    };
}

int_abs_diff_spec!(isize, usize, _extern_spec_isize_abs_diff);
int_abs_diff_spec!(i8, u8, _extern_spec_i8_abs_diff);
int_abs_diff_spec!(i16, u16, _extern_spec_i16_abs_diff);
int_abs_diff_spec!(i32, u32, _extern_spec_i32_abs_diff);
int_abs_diff_spec!(i64, u64, _extern_spec_i64_abs_diff);
int_abs_diff_spec!(i128, u128, _extern_spec_i128_abs_diff);
int_abs_diff_spec!(usize, usize, _extern_spec_usize_abs_diff);
int_abs_diff_spec!(u8, u8, _extern_spec_u8_abs_diff);
int_abs_diff_spec!(u16, u16, _extern_spec_u16_abs_diff);
int_abs_diff_spec!(u32, u32, _extern_spec_u32_abs_diff);
int_abs_diff_spec!(u64, u64, _extern_spec_u64_abs_diff);
int_abs_diff_spec!(u128, u128, _extern_spec_u128_abs_diff);

// A conversion to `U` that fails exactly when the value does not fit, specified through the
// source type: `fits` says the value is one of `U`, and `converts_to` relates it to the `U` it
// becomes.
#[thrust::crate_types_only]
#[thrust_macros::context]
trait TryIntoSpec<U>: core::convert::TryInto<U> + thrust_models::Model
where
    U: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn fits(self) -> bool;

    #[thrust_macros::predicate]
    fn converts_to(self, out: U) -> bool;
}

macro_rules! int_try_into_specs {
    ($($from:ident),*) => {
        $(int_try_into_specs!(
            @from $from => isize, i8, i16, i32, i64, i128, usize, u8, u16, u32, u64, u128
        );)*
    };
    (@from $from:ident => $($to:ident),*) => {
        $(
            #[thrust_macros::context]
            impl TryIntoSpec<$to> for $from {
                #[thrust_macros::predicate]
                fn fits(self) -> bool {
                    $to::MIN <= self && self <= $to::MAX
                }

                #[thrust_macros::predicate]
                fn converts_to(self, out: $to) -> bool {
                    out == self
                }
            }
        )*
    };
}

int_try_into_specs!(isize, i8, i16, i32, i64, i128, usize, u8, u16, u32, u64, u128);

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (T::fits(value) && thrust_models::exists(|x| result == Ok(x) && T::converts_to(value, x)))
    || (!T::fits(value) && thrust_models::exists(|e| result == Err(e)))
)]
fn _extern_spec_try_into<T, U>(value: T) -> Result<U, <T as core::convert::TryInto<U>>::Error>
    where T: TryIntoSpec<U>,
          U: thrust_models::Model,
          <T as core::convert::TryInto<U>>::Error: thrust_models::Model,
{
    <T as core::convert::TryInto<U>>::try_into(value)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (T::fits(value) && thrust_models::exists(|x| result == Ok(x) && T::converts_to(value, x)))
    || (!T::fits(value) && thrust_models::exists(|e| result == Err(e)))
)]
fn _extern_spec_try_from<T, U>(value: T) -> Result<U, <U as core::convert::TryFrom<T>>::Error>
    where T: TryIntoSpec<U>,
          U: core::convert::TryFrom<T> + thrust_models::Model,
          <U as core::convert::TryFrom<T>>::Error: thrust_models::Model,
{
    <U as core::convert::TryFrom<T>>::try_from(value)
}

// A `Vec` is modelled as a `Seq`: capacity overflow and allocation failure are outside the model,
// so `push`, `extend`, `from_iter` and the like require nothing for them. Creusot's `Vec::push`
// likewise has no precondition (`// can OOM` in creusot-std/src/std/vec.rs).
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result.len() == 0)]
fn _extern_spec_vec_new<T>() -> Vec<T> where T: thrust_models::Model {
    Vec::<T>::new()
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(!vec == (*vec).push(elem))]
fn _extern_spec_vec_push<T>(vec: &mut Vec<T>, elem: T)
    where T: thrust_models::Model
{
    Vec::push(vec, elem)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == (*vec).len())]
fn _extern_spec_vec_len<T>(vec: &Vec<T>) -> usize where T: thrust_models::Model {
    Vec::len(vec)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::in_bounds(index, *vec))]
#[thrust_macros::ensures(I::has_value(index, *vec, *result))]
fn _extern_spec_vec_index<T, I>(vec: &Vec<T>, index: I) -> &<I as std::slice::SliceIndex<[T]>>::Output
    where T: thrust_models::Model,
          I: SliceIndexSpec<T>,
          <I as std::slice::SliceIndex<[T]>>::Output: thrust_models::Model
{
    <Vec<T> as std::ops::Index<I>>::index(vec, index)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::in_bounds(index, *vec))]
#[thrust_macros::ensures(
    I::has_value(index, *vec, *result) &&
    I::store_value(index, *vec, !result, !vec) &&
    (!vec).len() == (*vec).len()
)]
fn _extern_spec_vec_index_mut<T, I>(vec: &mut Vec<T>, index: I) -> &mut <I as std::slice::SliceIndex<[T]>>::Output
    where T: thrust_models::Model,
          I: SliceIndexSpec<T>,
          <I as std::slice::SliceIndex<[T]>>::Output: thrust_models::Model
{
    <Vec<T> as std::ops::IndexMut<I>>::index_mut(vec, index)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((!vec).len() == 0)]
fn _extern_spec_vec_clear<T>(vec: &mut Vec<T>) where T: thrust_models::Model {
    Vec::clear(vec)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (
        (
            (*vec).len() > 0 &&
            !vec == (*vec).subsequence(0, (*vec).len() - 1) &&
            result == Some((*vec)[(*vec).len() - 1])
        ) || (
            (*vec).len() == 0 &&
            (!vec).len() == 0 &&
            result == None
        )
    )
)]
fn _extern_spec_vec_pop<T>(vec: &mut Vec<T>) -> Option<T> where T: thrust_models::Model {
    Vec::pop(vec)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == ((*vec).len() == 0))]
fn _extern_spec_vec_is_empty<T>(vec: &Vec<T>) -> bool where T: thrust_models::Model {
    Vec::is_empty(vec)
}

// The result is the subsequence of the old vector at the positions `kept`. The closure may change
// its state between calls, and a state cannot be named in a specification, so its precondition is
// asked at every state and its postcondition only says that some state returns what the call did:
// an element is kept only if `true` is possible, dropped only if `false` is.
// The length bound and the kept elements' postcondition are stated outside `kept`: deriving them
// from it takes an induction or an existential the solver does not find.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    thrust_models::forall(|c: thrust_models::model::Closure<F>, i: thrust_models::model::Int|
        (0 <= i && i < (*vec).len()) ==> thrust_macros::pre!(c((*vec)[i])))
)]
#[thrust_macros::ensures(
    (!vec).len() <= (*vec).len()
        && thrust_models::forall(|k: thrust_models::model::Int| (0 <= k && k < (!vec).len())
            ==> thrust_models::exists(|c: thrust_models::model::Closure<F>, d: thrust_models::model::Closure<F>|
                thrust_macros::post!(thrust_models::model::Mut::new(c, d)((!vec)[k]), true)))
        && thrust_models::exists(|kept: thrust_models::model::Seq<thrust_models::model::Int>|
            kept.len() == (!vec).len()
                && thrust_models::forall(|k: thrust_models::model::Int| (0 <= k && k < kept.len())
                    ==> (0 <= kept[k] && kept[k] < (*vec).len() && (!vec)[k] == (*vec)[kept[k]]
                        && (k + 1 >= kept.len() || kept[k] < kept[k + 1])))
            && thrust_models::forall(|i: thrust_models::model::Int| (0 <= i && i < (*vec).len())
                ==> thrust_models::exists(|k: thrust_models::model::Int| 0 <= k && k < kept.len() && kept[k] == i)
                || thrust_models::exists(|c: thrust_models::model::Closure<F>, d: thrust_models::model::Closure<F>|
                    thrust_macros::post!(thrust_models::model::Mut::new(c, d)((*vec)[i]), false))))
)]
fn _extern_spec_vec_retain<T, F>(vec: &mut Vec<T>, f: F)
    where T: thrust_models::Model,
          F: FnMut(&T) -> bool
{
    Vec::retain(vec, f)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (
        (*vec).len() > len &&
        !vec == (*vec).subsequence(0, len)
    ) || (
        (*vec).len() <= len &&
        !vec == *vec
    )
)]
fn _extern_spec_vec_truncate<T>(vec: &mut Vec<T>, len: usize) where T: thrust_models::Model {
    Vec::truncate(vec, len)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == *vec)]
fn _extern_spec_vec_as_slice<T>(vec: &Vec<T>) -> &[T]
    where T: thrust_models::Model
{
    Vec::as_slice(vec)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == *vec)]
fn _extern_spec_vec_deref<T>(vec: &Vec<T>) -> &[T]
    where T: thrust_models::Model
{
    <Vec<T> as std::ops::Deref>::deref(vec)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == *vec && !result == !vec && (!vec).len() == (*vec).len())]
fn _extern_spec_vec_deref_mut<T>(vec: &mut Vec<T>) -> &mut [T]
    where T: thrust_models::Model
{
    <Vec<T> as std::ops::DerefMut>::deref_mut(vec)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == *vec)]
fn _extern_spec_vec_as_ref<T>(vec: &Vec<T>) -> &[T]
    where T: thrust_models::Model
{
    <Vec<T> as AsRef<[T]>>::as_ref(vec)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == (*slice).len())]
fn _extern_spec_slice_len<T>(slice: &[T]) -> usize
    where T: thrust_models::Model
{
    <[T]>::len(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == ((*slice).len() == 0))]
fn _extern_spec_slice_is_empty<T>(slice: &[T]) -> bool
    where T: thrust_models::Model
{
    <[T]>::is_empty(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (index < (*slice).len() && result == Some(&(*slice)[index]))
    || ((*slice).len() <= index && result == None)
)]
fn _extern_spec_slice_get<T>(slice: &[T], index: usize) -> Option<&T>
    where T: thrust_models::Model
{
    <[T]>::get(slice, index)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (index < (*slice).len()
        && result == Some(thrust_models::model::Mut::new(
            (*slice)[index],
            (!slice)[index],
        ))
        && !slice == (*slice).store(index, (!slice)[index])
    )
    || ((*slice).len() <= index && result == None && !slice == *slice)
)]
fn _extern_spec_slice_get_mut<T>(slice: &mut [T], index: usize) -> Option<&mut T>
    where T: thrust_models::Model
{
    <[T]>::get_mut(slice, index)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*slice).len() > 0 && result == Some(&(*slice)[0]))
    || ((*slice).len() == 0 && result == None)
)]
fn _extern_spec_slice_first<T>(slice: &[T]) -> Option<&T>
    where T: thrust_models::Model
{
    <[T]>::first(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*slice).len() > 0
        && result == Some(thrust_models::model::Mut::new(
            (*slice)[0],
            (!slice)[0],
        ))
        && !slice == (*slice).store(0, (!slice)[0])
    )
    || ((*slice).len() == 0 && result == None && !slice == *slice)
)]
fn _extern_spec_slice_first_mut<T>(slice: &mut [T]) -> Option<&mut T>
    where T: thrust_models::Model
{
    <[T]>::first_mut(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*slice).len() > 0 && result == Some(&(*slice)[(*slice).len() - 1]))
    || ((*slice).len() == 0 && result == None)
)]
fn _extern_spec_slice_last<T>(slice: &[T]) -> Option<&T>
    where T: thrust_models::Model
{
    <[T]>::last(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*slice).len() > 0
        && result == Some(thrust_models::model::Mut::new(
            (*slice)[(*slice).len() - 1],
            (!slice)[(*slice).len() - 1],
        ))
        && !slice == (*slice).store(
            (*slice).len() - 1,
            (!slice)[(*slice).len() - 1],
        )
    )
    || ((*slice).len() == 0 && result == None && !slice == *slice)
)]
fn _extern_spec_slice_last_mut<T>(slice: &mut [T]) -> Option<&mut T>
    where T: thrust_models::Model
{
    <[T]>::last_mut(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*slice).len() > 0
        && result == Some((
            &(*slice)[0],
            &(*slice).subsequence(1, (*slice).len()),
        ))
    )
    || ((*slice).len() == 0 && result == None)
)]
fn _extern_spec_slice_split_first<T>(slice: &[T]) -> Option<(&T, &[T])>
    where T: thrust_models::Model
{
    <[T]>::split_first(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*slice).len() > 0
        && result == Some((
            &(*slice)[(*slice).len() - 1],
            &(*slice).subsequence(0, (*slice).len() - 1),
        ))
    )
    || ((*slice).len() == 0 && result == None)
)]
fn _extern_spec_slice_split_last<T>(slice: &[T]) -> Option<(&T, &[T])>
    where T: thrust_models::Model
{
    <[T]>::split_last(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*slice).len() > 0
        && (!slice).len() == (*slice).len()
        && result == Some((
            thrust_models::model::Mut::new((*slice)[0], (!slice)[0]),
            thrust_models::model::Mut::new(
                (*slice).subsequence(1, (*slice).len()),
                (!slice).subsequence(1, (!slice).len()),
            ),
        ))
    )
    || ((*slice).len() == 0 && result == None && !slice == *slice)
)]
fn _extern_spec_slice_split_first_mut<T>(slice: &mut [T]) -> Option<(&mut T, &mut [T])>
    where T: thrust_models::Model
{
    <[T]>::split_first_mut(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*slice).len() > 0
        && (!slice).len() == (*slice).len()
        && result == Some((
            thrust_models::model::Mut::new(
                (*slice)[(*slice).len() - 1],
                (!slice)[(!slice).len() - 1],
            ),
            thrust_models::model::Mut::new(
                (*slice).subsequence(0, (*slice).len() - 1),
                (!slice).subsequence(0, (!slice).len() - 1),
            ),
        ))
    )
    || ((*slice).len() == 0 && result == None && !slice == *slice)
)]
fn _extern_spec_slice_split_last_mut<T>(slice: &mut [T]) -> Option<(&mut T, &mut [T])>
    where T: thrust_models::Model
{
    <[T]>::split_last_mut(slice)
}

// `*slice` is the borrowed slice; std leaves its tail there, or the empty slice when it is empty,
// whose borrow then ends. Creusot's specification (creusot-std src/std/slice.rs).
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    ((*(*slice)).len() > 0
        && (!(*slice)).len() > 0
        && result == Some(thrust_models::model::Mut::new((*(*slice))[0], (!(*slice))[0]))
        && *(!slice) == (*(*slice)).subsequence(1, (*(*slice)).len())
        && !(!slice) == (!(*slice)).subsequence(1, (!(*slice)).len()))
    || (result == None
        && *(*slice) == thrust_models::model::Seq::empty()
        && !(*slice) == thrust_models::model::Seq::empty()
        && *(!slice) == thrust_models::model::Seq::empty()
        && !(!slice) == thrust_models::model::Seq::empty())
)]
fn _extern_spec_slice_split_off_first_mut<'a, T>(slice: &mut &'a mut [T]) -> Option<&'a mut T>
    where T: thrust_models::Model
{
    <[T]>::split_off_first_mut(slice)
}

#[thrust::crate_types_only]
#[thrust_macros::context]
trait SliceIndexSpec<T>: std::slice::SliceIndex<[T]> + thrust_models::Model
where
    T: thrust_models::Model,
    <Self as std::slice::SliceIndex<[T]>>::Output: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn in_bounds(self, seq: Vec<T>) -> bool;

    #[thrust_macros::predicate]
    fn has_value(
        self,
        seq: Vec<T>,
        out: <Self as std::slice::SliceIndex<[T]>>::Output,
    ) -> bool;

    #[thrust_macros::predicate]
    fn store_value(
        self,
        seq: Vec<T>,
        out: <Self as std::slice::SliceIndex<[T]>>::Output,
        new_seq: Vec<T>,
    ) -> bool;
}

#[thrust_macros::context]
impl<T> SliceIndexSpec<T> for usize
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn in_bounds(self, seq: Vec<T>) -> bool {
        self < seq.len()
    }

    #[thrust_macros::predicate]
    fn has_value(
        self,
        seq: Vec<T>,
        out: T,
    ) -> bool {
        seq[self] == out
    }

    #[thrust_macros::predicate]
    fn store_value(self, seq: Vec<T>, out: T, new_seq: Vec<T>) -> bool {
        new_seq == seq.store(self, out)
    }
}

#[thrust_macros::context]
impl<T> SliceIndexSpec<T> for std::ops::Range<usize>
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn in_bounds(self, seq: Vec<T>) -> bool {
        self.start <= self.end && self.end <= seq.len()
    }

    #[thrust_macros::predicate]
    fn has_value(self, seq: Vec<T>, out: [T]) -> bool {
        seq.subsequence(self.start, self.end) == out
    }

    #[thrust_macros::predicate]
    fn store_value(self, seq: Vec<T>, out: [T], new_seq: Vec<T>) -> bool {
        new_seq == seq.subsequence(0, self.start)
            .concat(out)
            .concat(seq.subsequence(self.end, seq.len()))
    }
}

#[thrust_macros::context]
impl<T> SliceIndexSpec<T> for std::ops::RangeFrom<usize>
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn in_bounds(self, seq: Vec<T>) -> bool {
        self.start <= seq.len()
    }

    #[thrust_macros::predicate]
    fn has_value(self, seq: Vec<T>, out: [T]) -> bool {
        seq.subsequence(self.start, seq.len()) == out
    }

    #[thrust_macros::predicate]
    fn store_value(self, seq: Vec<T>, out: [T], new_seq: Vec<T>) -> bool {
        new_seq == seq.subsequence(0, self.start).concat(out)
    }
}

#[thrust_macros::context]
impl<T> SliceIndexSpec<T> for std::ops::RangeTo<usize>
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn in_bounds(self, seq: Vec<T>) -> bool {
        self.end <= seq.len()
    }

    #[thrust_macros::predicate]
    fn has_value(self, seq: Vec<T>, out: [T]) -> bool {
        seq.subsequence(0, self.end) == out
    }

    #[thrust_macros::predicate]
    fn store_value(self, seq: Vec<T>, out: [T], new_seq: Vec<T>) -> bool {
        new_seq == out.concat(seq.subsequence(self.end, seq.len()))
    }
}

#[thrust_macros::context]
impl<T> SliceIndexSpec<T> for std::ops::RangeToInclusive<usize>
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn in_bounds(self, seq: Vec<T>) -> bool {
        self.end < seq.len()
    }

    #[thrust_macros::predicate]
    fn has_value(self, seq: Vec<T>, out: [T]) -> bool {
        seq.subsequence(0, self.end + 1) == out
    }

    #[thrust_macros::predicate]
    fn store_value(self, seq: Vec<T>, out: [T], new_seq: Vec<T>) -> bool {
        new_seq == out.concat(seq.subsequence(self.end + 1, seq.len()))
    }
}

#[thrust_macros::context]
impl<T> SliceIndexSpec<T> for std::ops::RangeFull
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn in_bounds(self, _seq: Vec<T>) -> bool {
        true
    }

    #[thrust_macros::predicate]
    fn has_value(self, seq: Vec<T>, out: [T]) -> bool {
        seq == out
    }

    #[thrust_macros::predicate]
    fn store_value(self, _seq: Vec<T>, out: [T], new_seq: Vec<T>) -> bool {
        new_seq == out
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::in_bounds(index, *slice))]
#[thrust_macros::ensures(I::has_value(index, *slice, *result))]
fn _extern_spec_slice_index<T, I>(slice: &[T], index: I) -> &<I as std::slice::SliceIndex<[T]>>::Output
    where T: thrust_models::Model,
          I: SliceIndexSpec<T>,
          <I as std::slice::SliceIndex<[T]>>::Output: thrust_models::Model
{
    <[T] as std::ops::Index<I>>::index(slice, index)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::in_bounds(index, *slice))]
#[thrust_macros::ensures(
    I::has_value(index, *slice, *result) &&
    I::store_value(index, *slice, !result, !slice) &&
    (!slice).len() == (*slice).len()
)]
fn _extern_spec_slice_index_mut<T, I>(slice: &mut [T], index: I) -> &mut <I as std::slice::SliceIndex<[T]>>::Output
    where T: thrust_models::Model,
          I: SliceIndexSpec<T>,
          <I as std::slice::SliceIndex<[T]>>::Output: thrust_models::Model
{
    <[T] as std::ops::IndexMut<I>>::index_mut(slice, index)
}

// `sort_by_key` permutes the slice: `p` maps each final position to the current position of the
// element it now holds, one to one and onto (Creusot's `permutation_of`, by a witness). That the
// result is sorted by the key is not stated. The key closure is called on the elements, in a state
// it reaches from `f` (`hist_inv!`), so a precondition on what it captures by `&` holds there.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    thrust_models::forall(|c: thrust_models::model::Closure<F>, i: thrust_models::model::Int|
        (thrust_macros::hist_inv!(f, c) && 0 <= i && i < (*slice).len())
            ==> thrust_macros::pre!(c(&(*slice)[i])))
)]
#[thrust_macros::ensures(
    (!slice).len() == (*slice).len()
        && thrust_models::exists(|p: thrust_models::model::Seq<thrust_models::model::Int>|
            p.len() == (*slice).len()
                && thrust_models::forall(|i: thrust_models::model::Int|
                    (0 <= i && i < (*slice).len())
                        ==> (0 <= p[i] && p[i] < (*slice).len() && (!slice)[i] == (*slice)[p[i]]))
                && thrust_models::forall(|i: thrust_models::model::Int, j: thrust_models::model::Int|
                    (0 <= i && i < (*slice).len() && 0 <= j && j < (*slice).len() && i != j)
                        ==> p[i] != p[j])
                && thrust_models::forall(|j: thrust_models::model::Int|
                    (0 <= j && j < (*slice).len())
                        ==> thrust_models::exists(|i: thrust_models::model::Int|
                            0 <= i && i < (*slice).len() && p[i] == j)))
)]
fn _extern_spec_slice_sort_by_key<T, K, F>(slice: &mut [T], f: F)
    where T: thrust_models::Model,
          K: Ord + thrust_models::Model,
          F: FnMut(&T) -> K
{
    <[T]>::sort_by_key(slice, f)
}

// `<[T]>::iter` and `<[T]>::iter_mut` start a fresh iterator at
// position 0 over the sequence they are given.

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    result.0 == *slice && result.1 == 0
        && <core::slice::Iter<'_, T> as IteratorSpec>::inv(result)
)]
fn _extern_spec_slice_iter<T>(slice: &[T]) -> core::slice::Iter<'_, T>
    where T: thrust_models::Model
{
    <[T]>::iter(slice)
}

// The length preservation is stated here because nothing else supplies it: the iterator's
// components are plain sequences, so no drop resolves them.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    result.0 == *slice && !result.1 == !slice && result.2 == 0
        && (!slice).len() == (*slice).len()
        && <core::slice::IterMut<'_, T> as IteratorSpec>::inv(result)
)]
fn _extern_spec_slice_iter_mut<T>(slice: &mut [T]) -> core::slice::IterMut<'_, T>
    where T: thrust_models::Model
{
    <[T]>::iter_mut(slice)
}

// `next` is specified once, through the predicates of `IteratorSpec`; a type gets a `next` by
// implementing the trait. `next` is total: `completed` covers every position at or past the end.
// `inv` is the state invariant, Creusot's type invariant: `next` requires and keeps it, so that an
// iterator whose `next` panics outside it (one building an index) can implement the trait, and
// `produces_refl` holds at the states that satisfy it. The laws are Creusot's; they let a loop
// over a type parameter accumulate what `next` produced.
#[thrust::crate_types_only]
#[thrust_macros::context]
#[thrust::def::iterator_spec]
trait IteratorSpec: std::iter::Iterator + thrust_models::Model
where
    Self::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool;

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<Self::Item>, o: Self) -> bool;

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool;

    // The state in which `fold` ends once it has handed out its items: `Iterator`'s `fold` calls
    // `next` until it answers `None`, which is `completed`.
    // - An impl whose `fold` std overrides with another path states it there, specialized as std
    //   specializes it (`Zip` on `TrustedRandomAccessNoCoerce`, `Take` on `TrustedRandomAccess`).
    // - An adapter whose `fold` (or `count`) folds its inner iterators states it through theirs
    //   (`Map`, `Enumerate`, `Cloned`, `Copied`, `Skip`, `Filter`, `Chain`).
    // - The others keep `completed`: their `fold` ends where `next` does. `Rev`'s runs the inner
    //   `rfold` and `&mut I`'s the inner `try_fold`, which over the impls here step by `next_back`
    //   or `next` (`ZipImpl` and `SpecTake` override neither).
    // `count`, `sum` and `fold` read it; `extend`, `collect` and `from_iter` allow it or
    // `completed`, as std runs `for_each` over a `TrustedLen` iterator, `try_fold` in the in-place
    // `collect` (`SourceIter`), and `next` otherwise; neither trait has a spec trait yet.
    // Paths with no spec trait yet are covered by `completed` cases that also allow them: `Zip`'s
    // general `completed` allows the zip unchanged where one side could complete (`SpecFold` over
    // two `TrustedLen` iterators), and `Skip`'s an unstepped inner iterator with no more than `n`
    // items. `max_by_key` runs `fold` after one `next` but reads `completed`, which holds at each
    // `fold_completed` here by those cases: removing them needs `max_by_key` to read
    // `fold_completed` first.
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        Self::completed(thrust_models::model::Mut::new(*self, !self))
    }

    #[thrust_macros::law]
    #[thrust_macros::requires(Self::inv(*a))]
    #[thrust_macros::ensures(Self::produces(*a, thrust_models::model::Seq::empty(), *a))]
    fn produces_refl(a: &Self);

    #[thrust_macros::law]
    #[thrust_macros::requires(Self::produces(*a, ab, *b) && Self::produces(*b, bc, *c))]
    #[thrust_macros::ensures(Self::produces(*a, ab.concat(bc), *c))]
    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    );
}

// std's `TrustedRandomAccessNoCoerce` with its `size`, and `TrustedRandomAccess`
// (core/src/iter/adapters/zip.rs), as spec traits, so that a spec impl specializes on them where
// std's impl does (`Zip`'s below). They are implemented for the std iterators std implements them
// for, with std's bounds. `size` is the number of items left, which std reads instead of calling
// `next`; the laws tie it to `produces`. Both are `#[thrust::sealed]`: no other impl can make a
// spec impl claim std's specialized behaviour for a type std does not specialize on.
#[thrust::sealed]
#[thrust_macros::context]
trait TrustedRandomAccessNoCoerceSpec: IteratorSpec
where
    Self::Item: thrust_models::Model,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int;

    #[thrust_macros::law]
    #[thrust_macros::ensures(Self::size(*a) >= 0)]
    fn size_nonneg(a: &Self);

    #[thrust_macros::law]
    #[thrust_macros::requires(Self::produces(*a, s, *b))]
    #[thrust_macros::ensures(Self::size(*b) == Self::size(*a) - s.len())]
    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self);
}

#[thrust::sealed]
trait TrustedRandomAccessSpec: TrustedRandomAccessNoCoerceSpec
where
    Self::Item: thrust_models::Model,
{
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::inv(*it))]
#[thrust_macros::ensures(
    I::inv(!it)
        && (result == None ==> I::completed(it))
        && thrust_models::forall(|x: <I::Item as thrust_models::Model>::Ty| result == Some(x)
            ==> I::produces(*it, thrust_models::model::Seq::singleton(x), !it))
)]
fn _extern_spec_iterator_next<I>(it: &mut I) -> Option<I::Item>
    where I: IteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::next(it)
}

// `nth` hands out the item after `n` others, or runs out first. Where it runs out, the iterator's
// state afterwards is left open: std's `Range::nth` moves the range to `end..end` where `next`
// would leave an inverted range as it is. std's adapters call `nth` (`Skip::next`), so an impl's
// own `nth` is checked against this; proving one needs the skipped items as a witness, which PCSat
// does not find unaided.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::inv(*it))]
#[thrust_macros::ensures(
    I::inv(!it)
        && (thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                   x: <I::Item as thrust_models::Model>::Ty|
                s.len() == n && result == Some(x) && I::produces(*it, s.push(x), !it))
            || (result == None
                && thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                          j: <I as thrust_models::Model>::Ty,
                                          j2: <I as thrust_models::Model>::Ty|
                    s.len() <= n && I::produces(*it, s, j) && I::completed(thrust_models::model::Mut::new(j, j2)))))
)]
fn _extern_spec_iterator_nth<I>(it: &mut I, n: usize) -> Option<I::Item>
    where I: IteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::nth(it, n)
}

// `find` calls the predicate on the items in order until it accepts one. The predicate's states
// `fs` along the items `s` it rejected form a chain in which each step is a call's postcondition,
// as `fold`'s below (Creusot's `Map`, creusot-std src/std/iter/map.rs). The result is the next
// item, accepted from the last state, or `None` where the iterator completes after `s`. The
// predicate is called only from the states of the chain, so its `pre!` is required there. Each
// step is `next`, which keeps `inv`. Creusot specifies no `find`. A predicate whose contract is
// inferred has its postcondition under the `forall` over the rejected items, as in
// tests/ui/pass/closure_find_first_unannotated.rs.
#[thrust_macros::predicate]
fn _iter_spec_find_chain<I, P>(
    iter: I,
    p: P,
    s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
    it: I,
    fs: thrust_models::model::Seq<P>,
) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    P: FnMut(&I::Item) -> bool,
{
    I::produces(iter, s, it)
        && fs.len() == s.len() + 1
        && fs[0] == p
        && thrust_macros::hist_inv!(p, fs[s.len()])
        && thrust_models::forall(|k: thrust_models::model::Int| !(0 <= k && k < s.len())
            || (thrust_macros::hist_inv!(p, fs[k])
                && thrust_macros::post!(thrust_models::model::Mut::new(fs[k], fs[k + 1])(&s[k]), false)))
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(*it)
        && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<P>>,
                                  x: <I::Item as thrust_models::Model>::Ty,
                                  it2: <I as thrust_models::Model>::Ty|
            (_iter_spec_find_chain::<I, P>(*it, predicate, s, it1, fs)
                && I::produces(it1, thrust_models::model::Seq::singleton(x), it2))
                ==> thrust_macros::pre!(fs[s.len()](&x)))
)]
#[thrust_macros::ensures(
    I::inv(!it)
        && thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<P>>|
            _iter_spec_find_chain::<I, P>(*it, predicate, s, it1, fs)
                && ((result == None && I::completed(thrust_models::model::Mut::new(it1, !it)))
                    || thrust_models::exists(|x: <I::Item as thrust_models::Model>::Ty,
                                              g: thrust_models::model::Closure<P>|
                        result == Some(x)
                            && I::produces(it1, thrust_models::model::Seq::singleton(x), !it)
                            && thrust_macros::post!(thrust_models::model::Mut::new(fs[s.len()], g)(&x), true))))
)]
fn _extern_spec_iterator_find<I, P>(it: &mut I, predicate: P) -> Option<I::Item>
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          P: FnMut(&I::Item) -> bool
{
    thrust_std_target!(
        <I as std::iter::Iterator>::find(it, predicate),
        <crate::std_transcriptions::StdBodies as crate::std_transcriptions::IteratorFindMethods<I, P>>::iterator_find(it, predicate)
    )
}

// `all` and `any` call the predicate on the items in order until it returns `stop` (`false` for
// `all`, `true` for `any`), as core's default and `slice::Iter`'s override do. `fs` is the chain
// of its states along the items `s` before, as in `find`, with the predicate taking `Item`. The
// conformance test (tests/ui/pass/std_specs/option.rs) checks `slice::Iter`'s override, a loop
// over `next`, against these contracts at every `IteratorSpec` type.
#[thrust_macros::predicate]
fn _iter_spec_short_circuit_chain<I, F>(
    iter: I,
    f: F,
    s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
    it: I,
    fs: thrust_models::model::Seq<F>,
    stop: bool,
) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    F: FnMut(I::Item) -> bool,
{
    I::produces(iter, s, it)
        && fs.len() == s.len() + 1
        && fs[0] == f
        && thrust_macros::hist_inv!(f, fs[s.len()])
        && thrust_models::forall(|k: thrust_models::model::Int| !(0 <= k && k < s.len())
            || (thrust_macros::hist_inv!(f, fs[k])
                && thrust_macros::post!(thrust_models::model::Mut::new(fs[k], fs[k + 1])(s[k]), !stop)))
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(*it)
        && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>,
                                  x: <I::Item as thrust_models::Model>::Ty,
                                  it2: <I as thrust_models::Model>::Ty|
            (_iter_spec_short_circuit_chain::<I, F>(*it, f, s, it1, fs, false)
                && I::produces(it1, thrust_models::model::Seq::singleton(x), it2))
                ==> thrust_macros::pre!(fs[s.len()](x)))
)]
#[thrust_macros::ensures(
    I::inv(!it)
        && thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>|
            _iter_spec_short_circuit_chain::<I, F>(*it, f, s, it1, fs, false)
                && ((result == true && I::completed(thrust_models::model::Mut::new(it1, !it)))
                    || thrust_models::exists(|x: <I::Item as thrust_models::Model>::Ty,
                                              g: thrust_models::model::Closure<F>|
                        result == false
                            && I::produces(it1, thrust_models::model::Seq::singleton(x), !it)
                            && thrust_macros::post!(thrust_models::model::Mut::new(fs[s.len()], g)(x), false))))
)]
fn _extern_spec_iterator_all<I, F>(it: &mut I, f: F) -> bool
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          F: FnMut(I::Item) -> bool
{
    thrust_std_target!(
        <I as std::iter::Iterator>::all(it, f),
        <crate::std_transcriptions::StdBodies as crate::std_transcriptions::IteratorMethods<I, F>>::iterator_all(it, f)
    )
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(*it)
        && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>,
                                  x: <I::Item as thrust_models::Model>::Ty,
                                  it2: <I as thrust_models::Model>::Ty|
            (_iter_spec_short_circuit_chain::<I, F>(*it, f, s, it1, fs, true)
                && I::produces(it1, thrust_models::model::Seq::singleton(x), it2))
                ==> thrust_macros::pre!(fs[s.len()](x)))
)]
#[thrust_macros::ensures(
    I::inv(!it)
        && thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>|
            _iter_spec_short_circuit_chain::<I, F>(*it, f, s, it1, fs, true)
                && ((result == false && I::completed(thrust_models::model::Mut::new(it1, !it)))
                    || thrust_models::exists(|x: <I::Item as thrust_models::Model>::Ty,
                                              g: thrust_models::model::Closure<F>|
                        result == true
                            && I::produces(it1, thrust_models::model::Seq::singleton(x), !it)
                            && thrust_macros::post!(thrust_models::model::Mut::new(fs[s.len()], g)(x), true))))
)]
fn _extern_spec_iterator_any<I, F>(it: &mut I, f: F) -> bool
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          F: FnMut(I::Item) -> bool
{
    thrust_std_target!(
        <I as std::iter::Iterator>::any(it, f),
        <crate::std_transcriptions::StdBodies as crate::std_transcriptions::IteratorMethods<I, F>>::iterator_any(it, f)
    )
}

// The sum of the first `n` items of `s`. It returns `Int`: the definition of a logic function
// is checked against the facts of its result type without those of a sequence's elements.
#[thrust_macros::logic]
#[thrust_macros::variant(n)]
fn seq_sum(
    s: thrust_models::model::Seq<<usize as thrust_models::Model>::Ty>,
    n: <usize as thrust_models::Model>::Ty,
) -> thrust_models::model::Int {
    if n <= 0 { 0 } else { seq_sum(s, n - 1) + s[n - 1] }
}

// `Iterator::sum` of `usize` (or `u128`) items into their type: core's `Sum` for an integer folds
// the items with `+` (core/src/iter/traits/accum.rs), running the iterator to its end, as Creusot
// states of `collect` (creusot-std/src/std/iter.rs 172-175). `+` is unbounded here, as everywhere
// without `THRUST_CHECK_OVERFLOW`, under which `sum` has no specification. Nor has it one with
// overflow checks on, where core's `+` panics past the type's maximum
// (`#[rustc_inherit_overflow_checks]`): a bound on every sum the iterator can produce, as Creusot's
// `enumerate` bounds what its iterator produces, gets no answer even for two items.
macro_rules! iterator_sum_spec {
    ($($t:ty => $name:ident),*) => {
        $(
            #[cfg(all(not(thrust_check_overflow), not(overflow_checks)))]
            #[thrust::extern_spec_fn]
            #[thrust_macros::requires(I::inv(it))]
            #[thrust_macros::ensures(
                thrust_models::exists(|
                    prod: thrust_models::model::Seq<<$t as thrust_models::Model>::Ty>,
                    done: <I as thrust_models::Model>::Ty,
                    fin: <I as thrust_models::Model>::Ty
                |
                    I::produces(it, prod, done)
                        && I::fold_completed(thrust_models::model::Mut::new(done, fin))
                        && result == seq_sum(prod, prod.len()))
            )]
            fn $name<I>(it: I) -> $t
                where I: IteratorSpec<Item = $t>
            {
                <I as std::iter::Iterator>::sum::<$t>(it)
            }
        )*
    };
}

iterator_sum_spec!(
    usize => _extern_spec_iterator_sum_usize,
    u128 => _extern_spec_iterator_sum_u128
);

// `Iterator::max_by_key`: core maps each item to its key and keeps the later of two items whose
// keys are equal (core/src/iter/traits/iterator.rs, `max_by_key`, and `cmp::max_by`), so the
// result is the last item of greatest key, `None` for no item. `f` is called once per item, in
// order; the key of an item is one `f` may return for it in some state. `f` is called only on the
// items `it` yields, in states it reaches from `f` (`hist_inv!`), so its precondition is required
// of those items in those states, as `sort_by_key`'s is.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(it)
        && thrust_models::forall(|c: thrust_models::model::Closure<F>,
                                  s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  x: <I::Item as thrust_models::Model>::Ty,
                                  i: <I as thrust_models::Model>::Ty|
            (thrust_macros::hist_inv!(f, c) && I::produces(it, s.push(x), i))
                ==> thrust_macros::pre!(c(&x)))
)]
#[thrust_macros::ensures(
    thrust_models::exists(|prod: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                           keys: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                           done: <I as thrust_models::Model>::Ty,
                           fin: <I as thrust_models::Model>::Ty|
        I::produces(it, prod, done)
            && I::completed(thrust_models::model::Mut::new(done, fin))
            && keys.len() == prod.len()
            && thrust_models::forall(|k: thrust_models::model::Int| (0 <= k && k < prod.len())
                ==> thrust_models::exists(|c: thrust_models::model::Closure<F>, d: thrust_models::model::Closure<F>|
                    thrust_macros::post!(thrust_models::model::Mut::new(c, d)(&prod[k]), keys[k])))
            && (result == None) == (prod.len() == 0)
            && thrust_models::forall(|x: <I::Item as thrust_models::Model>::Ty| (result == Some(x))
                ==> thrust_models::exists(|j: thrust_models::model::Int|
                    0 <= j && j < prod.len() && x == prod[j]
                        && thrust_models::forall(|k: thrust_models::model::Int| (0 <= k && k < prod.len())
                            ==> B::compares(keys[k], keys[j], Some(std::cmp::Ordering::Less))
                            || B::compares(keys[k], keys[j], Some(std::cmp::Ordering::Equal)))
                        && thrust_models::forall(|k: thrust_models::model::Int| (j < k && k < prod.len())
                            ==> B::compares(keys[k], keys[j], Some(std::cmp::Ordering::Less)))))
    )
)]
fn _extern_spec_iterator_max_by_key<I, B, F>(it: I, f: F) -> Option<I::Item>
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          B: Ord + PartialOrdSpec,
          F: FnMut(&I::Item) -> B
{
    <I as std::iter::Iterator>::max_by_key(it, f)
}

#[thrust_macros::context]
impl<'a, T> IteratorSpec for core::slice::Iter<'a, T>
where
    T: thrust_models::Model,
{
    #[cfg(not(thrust_check_overflow))]
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        self.1 <= self.0.len()
    }

    // A slice holds at most `usize::MAX` items, which `enumerate`'s precondition needs.
    #[cfg(thrust_check_overflow)]
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        self.1 <= self.0.len() && self.0.len() <= <usize>::MAX
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<&'a T>, o: Self) -> bool {
        self.0 == o.0
            && self.1 <= o.1
            && o.1 <= self.0.len()
            && visited.len() == o.1 - self.1
            && thrust_models::forall(|i: thrust_models::model::Int|
                !(0 <= i && i < visited.len()) || visited[i] == &self.0[self.1 + i])
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        (*self).1 >= (*self).0.len() && *self == !self
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[thrust_macros::context]
impl<'a, T> TrustedRandomAccessNoCoerceSpec for core::slice::Iter<'a, T>
where
    T: thrust_models::Model,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        if self.1 < self.0.len() {
            // A sum takes the sort of its first operand: `int_lit::<Int>(0)` makes it `Int`.
            thrust_models::model::int_lit::<thrust_models::model::Int>(0) + self.0.len() - self.1
        } else {
            0
        }
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}


impl<'a, T> TrustedRandomAccessSpec for core::slice::Iter<'a, T>
where
    T: thrust_models::Model,
{
}

// creusot-std's `IterMut` (Creusot 3620de437, creusot-std/src/std/slice.rs) over the model
// `(cur, fin, cursor)`: Creusot's `produces`, `self@.to_mut_seq() == visited.concat(tl@.to_mut_seq())`,
// keeps the two sequences and hands out the `Mut` pairs of the positions the cursor passes;
// `completed` is Creusot's `resolve(self) && (*self@)@ == Seq::empty()`, the cursor at the end;
// `inv` keeps the cursor in range and the final sequence as long as the current one, which
// Creusot's `view` of `IterMut` ensures. The tail the cursor has not reached keeps its prophecy
// unconstrained, so dropping the iterator early leaves the caller unable to say the untouched
// elements are unchanged; running it to `completed` is what the specification supports.
#[thrust_macros::context]
impl<'a, T> IteratorSpec for core::slice::IterMut<'a, T>
where
    T: thrust_models::Model,
{
    #[cfg(not(thrust_check_overflow))]
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        self.2 <= self.0.len() && (!self.1).len() == self.0.len()
    }

    // A slice holds at most `usize::MAX` items, which `enumerate`'s precondition needs.
    #[cfg(thrust_check_overflow)]
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        self.2 <= self.0.len() && (!self.1).len() == self.0.len() && self.0.len() <= <usize>::MAX
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<&'a mut T>, o: Self) -> bool {
        self.0 == o.0
            && self.1 == o.1
            && self.2 <= o.2
            && o.2 <= self.0.len()
            && visited.len() == o.2 - self.2
            && thrust_models::forall(|i: thrust_models::model::Int|
                !(0 <= i && i < visited.len())
                    || visited[i] == thrust_models::model::Mut::new(
                        self.0[self.2 + i],
                        (!self.1)[self.2 + i],
                    ))
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        (*self).2 >= (*self).0.len() && *self == !self
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

// std's are for every `T` (core/src/slice/iter.rs), as `Iter`'s.
#[thrust_macros::context]
impl<'a, T> TrustedRandomAccessNoCoerceSpec for core::slice::IterMut<'a, T>
where
    T: thrust_models::Model,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        if self.2 < self.0.len() {
            // A sum takes the sort of its first operand: `int_lit::<Int>(0)` makes it `Int`.
            thrust_models::model::int_lit::<thrust_models::model::Int>(0) + self.0.len() - self.2
        } else {
            0
        }
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}

impl<'a, T> TrustedRandomAccessSpec for core::slice::IterMut<'a, T>
where
    T: thrust_models::Model,
{
}

#[thrust_macros::context]
impl<T> IteratorSpec for std::vec::IntoIter<T>
where
    T: thrust_models::Model,
{
    #[cfg(not(thrust_check_overflow))]
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        self.1 <= self.0.len()
    }

    // A slice holds at most `usize::MAX` items, which `enumerate`'s precondition needs.
    #[cfg(thrust_check_overflow)]
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        self.1 <= self.0.len() && self.0.len() <= <usize>::MAX
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<T>, o: Self) -> bool {
        self.0 == o.0
            && self.1 <= o.1
            && o.1 <= self.0.len()
            && visited.len() == o.1 - self.1
            && thrust_models::forall(|i: thrust_models::model::Int|
                !(0 <= i && i < visited.len()) || visited[i] == self.0[self.1 + i])
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        (*self).1 >= (*self).0.len() && *self == !self
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

// std's is for `T: NonDrop`, that is `T: Copy` (alloc/src/vec/into_iter.rs), and not `TrustedRandomAccess`.
#[thrust_macros::context]
impl<T> TrustedRandomAccessNoCoerceSpec for std::vec::IntoIter<T>
where
    T: thrust_models::Model + Copy,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        if self.1 < self.0.len() {
            // A sum takes the sort of its first operand: `int_lit::<Int>(0)` makes it `Int`.
            thrust_models::model::int_lit::<thrust_models::model::Int>(0) + self.0.len() - self.1
        } else {
            0
        }
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}


#[thrust_macros::context]
impl<I> IteratorSpec for core::iter::Enumerate<I>
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        I::inv(self.0)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<(usize, I::Item)>, o: Self) -> bool {
        visited.len() == o.1 - self.1
            && thrust_models::exists(|inner: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>|
                I::produces(self.0, inner, o.0)
                    && inner.len() == visited.len()
                    && thrust_models::forall(|i: thrust_models::model::UInt|
                        !(0 <= i && i < inner.len()) || visited[i] == (self.1 + i, inner[i])))
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        I::completed(thrust_models::model::Mut::new((*self).0, (!self).0))
            && (*self).1 == (!self).1
    }

    // `fold` folds the inner iterator (core/src/iter/adapters/enumerate.rs).
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        I::fold_completed(thrust_models::model::Mut::new((*self).0, (!self).0))
            && (*self).1 == (!self).1
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[thrust_macros::context]
impl<I> TrustedRandomAccessNoCoerceSpec for core::iter::Enumerate<I>
where
    I: TrustedRandomAccessNoCoerceSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        I::size(self.0)
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}


impl<I> TrustedRandomAccessSpec for core::iter::Enumerate<I>
where
    I: TrustedRandomAccessSpec,
    I::Item: thrust_models::Model,
{
}

// std counts with the checked crate's overflow checks, so the count wraps after `usize::MAX`
// items. Without `THRUST_CHECK_OVERFLOW` integers are unbounded and overflow is not modelled; with it,
// the precondition bounds what the iterator can produce, as Creusot's does.
#[cfg(not(thrust_check_overflow))]
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result.0 == it && result.1 == 0)]
fn _extern_spec_iterator_enumerate<I>(it: I) -> core::iter::Enumerate<I>
    where I: IteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::enumerate(it)
}

#[cfg(thrust_check_overflow)]
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(it)
        && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  i: <I as thrust_models::Model>::Ty|
            I::produces(it, s, i) ==> s.len() <= <usize>::MAX)
)]
#[thrust_macros::ensures(result.0 == it && result.1 == 0)]
fn _extern_spec_iterator_enumerate<I>(it: I) -> core::iter::Enumerate<I>
    where I: IteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::enumerate(it)
}

// `completed` of the general `Zip::next`, Creusot's, which also allows the zip unchanged where one
// of the two could complete: std's `fold` over two `TrustedRandomAccessNoCoerce` iterators, or two
// `TrustedLen` ones, takes no item from the longer one once the shorter one is out. The spec impls
// below take it until one specialized as `ZipImpl::next` is overrides it.
#[thrust_macros::predicate]
fn _iter_spec_zip_completed<A, B>(z: &mut core::iter::Zip<A, B>) -> bool
where
    A: IteratorSpec,
    B: IteratorSpec,
    A::Item: thrust_models::Model,
    B::Item: thrust_models::Model,
{
        (A::completed(thrust_models::model::Mut::new((*z).0, (!z).0))
        && (*z).1 == (!z).1)
        || thrust_models::exists(|x: <A::Item as thrust_models::Model>::Ty|
            A::produces((*z).0, thrust_models::model::Seq::singleton(x), (!z).0)
                && B::completed(thrust_models::model::Mut::new((*z).1, (!z).1)))
        || (*z == !z
            && (thrust_models::exists(|a: <A as thrust_models::Model>::Ty|
                    A::completed(thrust_models::model::Mut::new((*z).0, a)))
                || thrust_models::exists(|b: <B as thrust_models::Model>::Ty|
                    B::completed(thrust_models::model::Mut::new((*z).1, b)))))
}

// std's `Zip` selects its `next` and `fold` by specialization (`ZipImpl` and `SpecFold` in
// core/src/iter/adapters/zip.rs). This impl states the general ones; the two below specialize
// `fold_completed` on two `TrustedRandomAccessNoCoerce` iterators and `completed` on two
// `TrustedRandomAccess` ones, as `ZipImpl` does.
#[thrust_macros::context]
impl<A, B> IteratorSpec for core::iter::Zip<A, B>
where
    A: IteratorSpec,
    B: IteratorSpec,
    A::Item: thrust_models::Model,
    B::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        A::inv(self.0) && B::inv(self.1)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<(A::Item, B::Item)>, o: Self) -> bool {
        thrust_models::exists(|xs: thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>| thrust_models::exists(|ys: thrust_models::model::Seq<<B::Item as thrust_models::Model>::Ty>|
            A::produces(self.0, xs, o.0)
                && B::produces(self.1, ys, o.1)
                && xs.len() == visited.len()
                && ys.len() == visited.len()
                && thrust_models::forall(|i: thrust_models::model::Int|
                    !(0 <= i && i < visited.len()) || visited[i] == (xs[i], ys[i]))))
    }

    #[thrust_macros::predicate]
    default fn completed(&mut self) -> bool {
        _iter_spec_zip_completed::<A, B>(self)
    }

    // The general `fold` calls `next` (`SpecFold`); specialized below as `ZipImpl::fold` is.
    #[thrust_macros::predicate]
    default fn fold_completed(&mut self) -> bool {
        Self::completed(thrust_models::model::Mut::new(*self, !self))
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

// std's `ZipImpl` for two `TrustedRandomAccessNoCoerce` iterators: `fold`, which `count`, `sum`,
// `for_each` and `extend` run, hands out the items by index up to the smaller size and stops,
// stepping neither iterator (core/src/iter/adapters/zip.rs). `completed` stays the general one, which
// the impl for two `TrustedRandomAccess` iterators below overrides.
#[thrust_macros::context]
impl<A, B> IteratorSpec for core::iter::Zip<A, B>
where
    A: TrustedRandomAccessNoCoerceSpec,
    B: TrustedRandomAccessNoCoerceSpec,
    A::Item: thrust_models::Model,
    B::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    default fn completed(&mut self) -> bool {
        _iter_spec_zip_completed::<A, B>(self)
    }

    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        *self == !self && (A::size((*self).0) == 0 || B::size((*self).1) == 0)
    }
}

// std's `ZipImpl` for two `TrustedRandomAccess` iterators: `next` hands out the items by index and
// answers `None` once it has handed out as many as the smaller size, stepping neither iterator
// (core/src/iter/adapters/zip.rs). A `Map` on the longer side does not run its closure on the item
// the general `next` takes from it, and a `Skip` of size 0 does not drop its `n` items.
#[thrust_macros::context]
impl<A, B> IteratorSpec for core::iter::Zip<A, B>
where
    A: TrustedRandomAccessSpec,
    B: TrustedRandomAccessSpec,
    A::Item: thrust_models::Model,
    B::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        *self == !self && (A::size((*self).0) == 0 || B::size((*self).1) == 0)
    }
}

#[thrust_macros::context]
impl<A, B> TrustedRandomAccessNoCoerceSpec for core::iter::Zip<A, B>
where
    A: TrustedRandomAccessNoCoerceSpec,
    B: TrustedRandomAccessNoCoerceSpec,
    A::Item: thrust_models::Model,
    B::Item: thrust_models::Model,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        if A::size(self.0) <= B::size(self.1) { A::size(self.0) } else { B::size(self.1) }
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}


impl<A, B> TrustedRandomAccessSpec for core::iter::Zip<A, B>
where
    A: TrustedRandomAccessSpec,
    B: TrustedRandomAccessSpec,
    A::Item: thrust_models::Model,
    B::Item: thrust_models::Model,
{
}

// The adapters below follow Creusot's (creusot-std src/std/iter/skip.rs, take.rs, cloned.rs,
// copied.rs and the constructors in src/std/iter.rs).

// The first `next` drops the `n` items ahead of the first item it hands out (std calls `nth`).
// `completed` leaves the inner iterator's state after the call open: where `nth` gives up, it can
// leave the inner iterator elsewhere than `next` would (an inverted `Range` is set to `end..end`).
// Over a `TrustedRandomAccess` inner, std's `Zip::next`, `Take::fold` and in-place `collect` read
// the `Skip`'s size, the inner's less `n`, and take nothing from it when that is 0 (core/src/iter/
// adapters/skip.rs), so `completed` also allows the `Skip` unchanged when the inner cannot produce
// more than `n` items: a `Map` inside does not run its closure on them.
#[thrust_macros::context]
impl<I> IteratorSpec for core::iter::Skip<I>
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        I::inv(self.0)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<I::Item>, o: Self) -> bool {
        (visited.len() == 0 && self == o)
            || (o.1 == 0
                && visited.len() > 0
                && thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>|
                    s.len() == self.1 && I::produces(self.0, s.concat(visited), o.0)))
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        (!self).1 == 0
            && thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                      j: I::Ty,
                                      j2: I::Ty|
                s.len() <= (*self).1
                    && I::produces((*self).0, s, j)
                    && I::completed(thrust_models::model::Mut::new(j, j2)))
            || (*self == !self
                && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                          j: I::Ty|
                    !I::produces((*self).0, s, j) || s.len() <= (*self).1))
    }

    // `fold` drops the `n` items by `nth`, giving up where the inner iterator has fewer, and then
    // folds the inner iterator (core/src/iter/adapters/skip.rs).
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        (!self).1 == 0
            && (thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>, j: I::Ty, j2: I::Ty|
                    s.len() < (*self).1
                        && I::produces((*self).0, s, j)
                        && I::completed(thrust_models::model::Mut::new(j, j2)))
                || thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>, j: I::Ty|
                    s.len() == (*self).1
                        && I::produces((*self).0, s, j)
                        && I::fold_completed(thrust_models::model::Mut::new(j, (!self).0))))
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[thrust_macros::context]
impl<I> TrustedRandomAccessNoCoerceSpec for core::iter::Skip<I>
where
    I: TrustedRandomAccessNoCoerceSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        if I::size(self.0) > self.1 { I::size(self.0) - self.1 } else { 0 }
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}


impl<I> TrustedRandomAccessSpec for core::iter::Skip<I>
where
    I: TrustedRandomAccessSpec,
    I::Item: thrust_models::Model,
{
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result.0 == it && result.1 == n)]
fn _extern_spec_iterator_skip<I>(it: I, n: usize) -> core::iter::Skip<I>
    where I: IteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::skip(it, n)
}

// `next` counts down before it asks the inner iterator, but `try_fold` and `advance_by` do not
// count the call on which the inner iterator runs out, so `completed` allows either count.
#[thrust_macros::context]
impl<I> IteratorSpec for core::iter::Take<I>
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        I::inv(self.0)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<I::Item>, o: Self) -> bool {
        self.1 == o.1 + visited.len() && I::produces(self.0, visited, o.0)
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        ((*self).1 == 0 && *self == !self)
            || ((*self).1 > 0
                && ((*self).1 == (!self).1 + 1 || (*self).1 == (!self).1)
                && I::completed(thrust_models::model::Mut::new((*self).0, (!self).0)))
    }

    // `fold` and `for_each` go through `try_fold` (`SpecTake`); specialized below.
    #[thrust_macros::predicate]
    default fn fold_completed(&mut self) -> bool {
        Self::completed(thrust_models::model::Mut::new(*self, !self))
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

// std's `SpecTake` over a `TrustedRandomAccess` iterator: `fold` and `for_each` hand out the items by
// index up to the smaller of `n` and its size and stop, without calling its `next`
// (core/src/iter/adapters/take.rs).
#[thrust_macros::context]
impl<I> IteratorSpec for core::iter::Take<I>
where
    I: TrustedRandomAccessSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        *self == !self && ((*self).1 == 0 || I::size((*self).0) == 0)
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result.0 == it && result.1 == n)]
fn _extern_spec_iterator_take<I>(it: I, n: usize) -> core::iter::Take<I>
    where I: IteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::take(it, n)
}

// Each item is a clone of the referent the inner iterator hands out, which is the referent itself
// in the model.
#[thrust_macros::context]
impl<'a, I, T> IteratorSpec for core::iter::Cloned<I>
where
    I: IteratorSpec<Item = &'a T>,
    T: thrust_models::Model + Clone + 'a,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        I::inv(self)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<T>, o: Self) -> bool {
        thrust_models::exists(|s: thrust_models::model::Seq<&'a <T as thrust_models::Model>::Ty>|
            I::produces(self, s, o)
                && s.len() == visited.len()
                && thrust_models::forall(|i: thrust_models::model::Int|
                    !(0 <= i && i < visited.len()) || s[i] == &visited[i]))
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        I::completed(thrust_models::model::Mut::new(*self, !self))
    }

    // `fold` folds the inner iterator (core/src/iter/adapters/cloned.rs).
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        I::fold_completed(thrust_models::model::Mut::new(*self, !self))
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[thrust_macros::context]
impl<'a, I, T> TrustedRandomAccessNoCoerceSpec for core::iter::Cloned<I>
where
    I: TrustedRandomAccessNoCoerceSpec<Item = &'a T>,
    T: thrust_models::Model + Clone + 'a,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        I::size(self)
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}


impl<'a, I, T> TrustedRandomAccessSpec for core::iter::Cloned<I>
where
    I: TrustedRandomAccessSpec<Item = &'a T>,
    T: thrust_models::Model + Clone + 'a,
{
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == it)]
fn _extern_spec_iterator_cloned<'a, I, T>(it: I) -> core::iter::Cloned<I>
    where I: IteratorSpec<Item = &'a T>,
          T: thrust_models::Model + Clone + 'a
{
    <I as std::iter::Iterator>::cloned(it)
}

#[thrust_macros::context]
impl<'a, I, T> IteratorSpec for core::iter::Copied<I>
where
    I: IteratorSpec<Item = &'a T>,
    T: thrust_models::Model + Copy + 'a,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        I::inv(self)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<T>, o: Self) -> bool {
        thrust_models::exists(|s: thrust_models::model::Seq<&'a <T as thrust_models::Model>::Ty>|
            I::produces(self, s, o)
                && s.len() == visited.len()
                && thrust_models::forall(|i: thrust_models::model::Int|
                    !(0 <= i && i < visited.len()) || s[i] == &visited[i]))
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        I::completed(thrust_models::model::Mut::new(*self, !self))
    }

    // `fold` folds the inner iterator (core/src/iter/adapters/copied.rs).
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        I::fold_completed(thrust_models::model::Mut::new(*self, !self))
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[thrust_macros::context]
impl<'a, I, T> TrustedRandomAccessNoCoerceSpec for core::iter::Copied<I>
where
    I: TrustedRandomAccessNoCoerceSpec<Item = &'a T>,
    T: thrust_models::Model + Copy + 'a,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        I::size(self)
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}


impl<'a, I, T> TrustedRandomAccessSpec for core::iter::Copied<I>
where
    I: TrustedRandomAccessSpec<Item = &'a T>,
    T: thrust_models::Model + Copy + 'a,
{
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == it)]
fn _extern_spec_iterator_copied<'a, I, T>(it: I) -> core::iter::Copied<I>
    where I: IteratorSpec<Item = &'a T>,
          T: thrust_models::Model + Copy + 'a
{
    <I as std::iter::Iterator>::copied(it)
}

// A range of integers yields its start and steps it up to its end, as Creusot's `Range` does
// (creusot-std/src/std/iter/range.rs).
macro_rules! range_iterator_spec {
    ($($t:ty)*) => {
        $(
            #[allow(warnings)]
            #[thrust_macros::context]
            impl IteratorSpec for core::ops::Range<$t> {
                #[thrust_macros::predicate]
                fn inv(self) -> bool {
                    true
                }

                #[thrust_macros::predicate]
                fn produces(self, visited: Vec<$t>, o: Self) -> bool {
                    self.end == o.end
                        && self.start <= o.start
                        && (visited.len() == 0 || o.start <= o.end)
                        && visited.len() == o.start - self.start
                        && thrust_models::forall(|i: thrust_models::model::Int|
                            !(0 <= i && i < visited.len()) || visited[i] == self.start + i)
                }

                #[thrust_macros::predicate]
                fn completed(&mut self) -> bool {
                    (*self).start >= (*self).end && *self == !self
                }

                fn produces_refl(a: &Self) {}

                fn produces_trans(
                    a: &Self,
                    ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
                    b: &Self,
                    bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
                    c: &Self,
                ) {
                }
            }
        )*
    };
}

range_iterator_spec!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize);

// std's `TrustedRandomAccess` impls for ranges (`unsafe_range_trusted_random_access_impl!` in
// core/src/iter/range.rs), with its lists and cfgs.
macro_rules! range_trusted_random_access_spec {
    ($($t:ty)*) => {
        $(
            #[allow(warnings)]
            #[thrust_macros::context]
            impl TrustedRandomAccessNoCoerceSpec for core::ops::Range<$t> {
                #[thrust_macros::logic]
                fn size(self) -> thrust_models::model::Int {
                    if self.start < self.end {
                        thrust_models::model::int_lit::<thrust_models::model::Int>(0) + self.end - self.start
                    } else {
                        0
                    }
                }

                fn size_nonneg(a: &Self) {}

                fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
            }


            impl TrustedRandomAccessSpec for core::ops::Range<$t> {}
        )*
    };
}

range_trusted_random_access_spec!(usize u8 u16 isize i8 i16);
#[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
range_trusted_random_access_spec!(u32 i32);
#[cfg(target_pointer_width = "64")]
range_trusted_random_access_spec!(u64 i64);

// std's `Map`, Creusot's `Map` (creusot-std/src/std/iter/map.rs) in the form of the case study's
// adapter (fork tests/rustc_coroutine/thrust/iter.rs): `produces` carries the input items and the
// chain of closure states, each call's postcondition relating two consecutive states. The
// closure may be called on every item the iterator can still yield (`map_next_precondition`),
// a call keeps that so for the next item (`map_preservation_inv`), and both hold again from any
// completed state (`map_reinitialize`).
#[thrust_macros::predicate]
fn map_next_precondition<I, B, F>(iter: I, func: F) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    F: FnMut(I::Item) -> B,
{
    thrust_models::forall(|e: <I::Item as thrust_models::Model>::Ty| thrust_models::forall(|i: <I as thrust_models::Model>::Ty|
        !I::produces(iter, thrust_models::model::Seq::singleton(e), i) || thrust_macros::pre!(func(e))))
}

#[thrust_macros::predicate]
fn map_preservation_inv<I, B, F>(iter: I, func: F) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    F: FnMut(I::Item) -> B,
{
    thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                           e1: <I::Item as thrust_models::Model>::Ty,
                           e2: <I::Item as thrust_models::Model>::Ty,
                           i: <I as thrust_models::Model>::Ty,
                           f1: thrust_models::model::Closure<F>,
                           f2: thrust_models::model::Closure<F>,
                           b: <B as thrust_models::Model>::Ty|
        !(thrust_macros::hist_inv!(func, f1)
            && I::produces(iter, s.push(e1).push(e2), i)
            && thrust_macros::pre!(f1(e1))
            && thrust_macros::post!(thrust_models::model::Mut::new(f1, f2)(e1), b))
            || thrust_macros::pre!(f2(e2)))
}

#[thrust_macros::predicate]
fn map_reinitialize<I, B, F>(func: F) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    F: FnMut(I::Item) -> B,
{
    thrust_models::forall(|cur: <I as thrust_models::Model>::Ty,
                           fin: <I as thrust_models::Model>::Ty,
                           f: thrust_models::model::Closure<F>|
        !(thrust_macros::hist_inv!(func, f) && I::completed(thrust_models::model::Mut::new(cur, fin)))
            || (map_next_precondition::<I, B, F>(fin, f) && map_preservation_inv::<I, B, F>(fin, f)))
}

#[thrust_macros::context]
impl<I, B, F> IteratorSpec for core::iter::Map<I, F>
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    F: FnMut(I::Item) -> B,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        map_reinitialize::<I, B, F>(self.1)
            && map_preservation_inv::<I, B, F>(self.0, self.1)
            && I::inv(self.0)
            && map_next_precondition::<I, B, F>(self.0, self.1)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<B>, o: Self) -> bool {
        thrust_macros::hist_inv!(self.1, o.1)
            && thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                      fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>|
                s.len() == visited.len()
                    && I::produces(self.0, s, o.0)
                    && fs.len() == visited.len() + 1
                    && fs[0] == self.1
                    && fs[visited.len()] == o.1
                    && thrust_models::forall(|k: thrust_models::model::Int|
                        !(0 <= k && k < visited.len())
                            || (thrust_macros::hist_inv!(self.1, fs[k])
                                && thrust_macros::post!(thrust_models::model::Mut::new(fs[k], fs[k + 1])(s[k]), visited[k]))))
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        I::completed(thrust_models::model::Mut::new((*self).0, (!self).0)) && (*self).1 == (!self).1
    }

    // `fold` folds the inner iterator (core/src/iter/adapters/map.rs).
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        I::fold_completed(thrust_models::model::Mut::new((*self).0, (!self).0)) && (*self).1 == (!self).1
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[thrust_macros::context]
impl<I, B, F> TrustedRandomAccessNoCoerceSpec for core::iter::Map<I, F>
where
    I: TrustedRandomAccessNoCoerceSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    F: FnMut(I::Item) -> B,
{
    #[thrust_macros::logic]
    fn size(self) -> thrust_models::model::Int {
        I::size(self.0)
    }

    fn size_nonneg(a: &Self) {}

    fn size_produces(a: &Self, s: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>, b: &Self) {}
}


impl<I, B, F> TrustedRandomAccessSpec for core::iter::Map<I, F>
where
    I: TrustedRandomAccessSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    F: FnMut(I::Item) -> B,
{
}

// `Iterator::map`, Creusot's (creusot-std/src/std/iter.rs, `map`): the closure may be called on
// every item, and keeps that so, as `inv` above states. The first item's `pre!` is written out
// (`map_next_precondition`), which names the closure's precondition as what the call asks of it.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(it)
        && map_reinitialize::<I, B, F>(f)
        && map_preservation_inv::<I, B, F>(it, f)
        && thrust_models::forall(|e: <I::Item as thrust_models::Model>::Ty, i: <I as thrust_models::Model>::Ty|
            I::produces(it, thrust_models::model::Seq::singleton(e), i) ==> thrust_macros::pre!(f(e)))
)]
#[thrust_macros::ensures(result.0 == it && result.1 == f)]
fn _extern_spec_iterator_map<I, B, F>(it: I, f: F) -> core::iter::Map<I, F>
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          B: thrust_models::Model,
          F: FnMut(I::Item) -> B
{
    <I as std::iter::Iterator>::map(it, f)
}

// `option::IntoIter`, Creusot's (creusot-std/src/std/option.rs 667-689): the option's item, then
// nothing.
#[thrust_macros::context]
impl<T> IteratorSpec for core::option::IntoIter<T>
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        true
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<T>, o: Self) -> bool {
        (visited.len() == 0 && self == o)
            || thrust_models::exists(|e: <T as thrust_models::Model>::Ty|
                self == Some(e) && visited == thrust_models::model::Seq::singleton(e) && o == None)
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        *self == None && *self == !self
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

// `next_back` is specified once, through `produces_back`, as `next` is through `produces`
// (Creusot's `DoubleEndedIteratorSpec`, creusot-std src/std/iter.rs). A type gets a `next_back`
// by implementing the trait.
#[thrust::crate_types_only]
#[thrust_macros::context]
trait DoubleEndedIteratorSpec: std::iter::DoubleEndedIterator + IteratorSpec
where
    Self::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn produces_back(self, visited: Vec<Self::Item>, o: Self) -> bool;

    #[thrust_macros::law]
    #[thrust_macros::requires(Self::inv(*a))]
    #[thrust_macros::ensures(Self::produces_back(*a, thrust_models::model::Seq::empty(), *a))]
    fn produces_back_refl(a: &Self);

    #[thrust_macros::law]
    #[thrust_macros::requires(Self::produces_back(*a, ab, *b) && Self::produces_back(*b, bc, *c))]
    #[thrust_macros::ensures(Self::produces_back(*a, ab.concat(bc), *c))]
    fn produces_back_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    );
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::inv(*it))]
#[thrust_macros::ensures(
    I::inv(!it)
        && (result == None ==> I::completed(it))
        && thrust_models::forall(|x: <I::Item as thrust_models::Model>::Ty| result == Some(x)
            ==> I::produces_back(*it, thrust_models::model::Seq::singleton(x), !it))
)]
fn _extern_spec_double_ended_iterator_next_back<I>(it: &mut I) -> Option<I::Item>
    where I: DoubleEndedIteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::DoubleEndedIterator>::next_back(it)
}

// Creusot's `produces_back` of `Range` (creusot-std src/std/iter/range.rs, 3620de437) bounds the
// length by `o.end - self.end`, which is never positive, and starts the items at `end`; here the
// length is what the end moved down by and the first item is `end - 1`.
macro_rules! range_double_ended_iterator_spec {
    ($($t:ty)*) => {
        $(
            #[allow(warnings)]
            #[thrust_macros::context]
            impl DoubleEndedIteratorSpec for core::ops::Range<$t> {
                #[thrust_macros::predicate]
                fn produces_back(self, visited: Vec<$t>, o: Self) -> bool {
                    self.start == o.start
                        && o.end <= self.end
                        && (visited.len() == 0 || o.start <= o.end)
                        && visited.len() == self.end - o.end
                        && thrust_models::forall(|i: thrust_models::model::Int|
                            !(0 <= i && i < visited.len()) || visited[i] == self.end - 1 - i)
                }

                fn produces_back_refl(a: &Self) {}

                fn produces_back_trans(
                    a: &Self,
                    ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
                    b: &Self,
                    bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
                    c: &Self,
                ) {
                }
            }
        )*
    };
}

range_double_ended_iterator_spec!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize);

// An inclusive range is empty once `exhausted` is set or its start passes its end; it then yields
// nothing more, whatever its bounds are. Creusot's `RangeInclusive` (creusot-std
// src/std/iter/range.rs), with the difference of its `range_inclusive_len` split by which of the
// two ranges are empty.
macro_rules! range_inclusive_iterator_spec {
    ($($t:ty)*) => {
        $(
            #[allow(warnings)]
            #[thrust_macros::context]
            impl IteratorSpec for core::ops::RangeInclusive<$t> {
                #[thrust_macros::predicate]
                fn inv(self) -> bool {
                    true
                }

                #[thrust_macros::predicate]
                fn produces(self, visited: Vec<$t>, o: Self) -> bool {
                    (!(self.2 || !(self.0 <= self.1)) || (visited.len() == 0 && (o.2 || !(o.0 <= o.1))))
                        && (self.2 || !(self.0 <= self.1) || o.2 || !(o.0 <= o.1)
                            || (self.1 == o.1 && visited.len() == o.0 - self.0))
                        && (self.2 || !(self.0 <= self.1) || !(o.2 || !(o.0 <= o.1))
                            || visited.len() == self.1 - self.0 + 1)
                        && thrust_models::forall(|i: thrust_models::model::Int|
                            !(0 <= i && i < visited.len()) || visited[i] == self.0 + i)
                }

                #[thrust_macros::predicate]
                fn completed(&mut self) -> bool {
                    ((*self).2 || !((*self).0 <= (*self).1))
                        && ((!self).2 || !((!self).0 <= (!self).1))
                }

                fn produces_refl(a: &Self) {}

                fn produces_trans(
                    a: &Self,
                    ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
                    b: &Self,
                    bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
                    c: &Self,
                ) {
                }
            }

            #[allow(warnings)]
            #[thrust_macros::context]
            impl DoubleEndedIteratorSpec for core::ops::RangeInclusive<$t> {
                #[thrust_macros::predicate]
                fn produces_back(self, visited: Vec<$t>, o: Self) -> bool {
                    (!(self.2 || !(self.0 <= self.1)) || (visited.len() == 0 && (o.2 || !(o.0 <= o.1))))
                        && (self.2 || !(self.0 <= self.1) || o.2 || !(o.0 <= o.1)
                            || (self.0 == o.0 && visited.len() == self.1 - o.1))
                        && (self.2 || !(self.0 <= self.1) || !(o.2 || !(o.0 <= o.1))
                            || visited.len() == self.1 - self.0 + 1)
                        && thrust_models::forall(|i: thrust_models::model::Int|
                            !(0 <= i && i < visited.len()) || visited[i] == self.1 - i)
                }

                fn produces_back_refl(a: &Self) {}

                fn produces_back_trans(
                    a: &Self,
                    ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
                    b: &Self,
                    bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
                    c: &Self,
                ) {
                }
            }
        )*
    };
}

range_inclusive_iterator_spec!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize);

// `start..=end` is `RangeInclusive::new(start, end)`.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result.0 == start && result.1 == end && !result.2)]
fn _extern_spec_range_inclusive_new<Idx>(start: Idx, end: Idx) -> core::ops::RangeInclusive<Idx>
    where Idx: thrust_models::Model
{
    core::ops::RangeInclusive::new(start, end)
}

// Creusot's `Rev` (creusot-std src/std/iter/rev.rs): the items of the inner iterator taken from
// the back.
#[thrust_macros::context]
impl<I> IteratorSpec for core::iter::Rev<I>
where
    I: DoubleEndedIteratorSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        I::inv(self)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<I::Item>, o: Self) -> bool {
        I::produces_back(self, visited, o)
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        I::completed(thrust_models::model::Mut::new(*self, !self))
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == it)]
fn _extern_spec_iterator_rev<I>(it: I) -> core::iter::Rev<I>
    where I: DoubleEndedIteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::rev(it)
}

// Creusot's `Filter` (creusot-std src/std/iter/filter.rs). The predicate has no precondition,
// keeps its captures and answers each item one way (`_iter_spec_filter_closure`), as Creusot
// requires. `produces` takes the inner items `s` and the increasing positions `idx` in `s` of the
// items handed out (Creusot's `Mapping<Int, Int>`): exactly the items on which the predicate
// answers `true`.
#[thrust_macros::predicate]
fn _iter_spec_filter_closure<I, P>() -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    P: FnMut(&I::Item) -> bool,
{
    thrust_models::forall(|f: thrust_models::model::Closure<P>, x: <I::Item as thrust_models::Model>::Ty|
        thrust_macros::pre!(f(&x)))
        && thrust_models::forall(|f: thrust_models::model::Closure<P>, g: thrust_models::model::Closure<P>|
            !thrust_macros::hist_inv!(f, g) || f == g)
        && thrust_models::forall(|f: thrust_models::model::Closure<P>,
                                  g: thrust_models::model::Closure<P>,
                                  x: <I::Item as thrust_models::Model>::Ty|
            !(thrust_macros::post!(thrust_models::model::Mut::new(f, g)(&x), true)
                && thrust_macros::post!(thrust_models::model::Mut::new(f, g)(&x), false)))
}

// `Filter`'s `produces` with the inner iterator's items `s` and the index map `idx` given: the items
// visited are those of `s` at the increasing positions `idx`, the closure answered `true` on the items
// at those positions and `false` on the others.
#[thrust_macros::predicate]
fn _iter_spec_filter_produces_at<I, P>(
    s0: core::iter::Filter<I, P>,
    visited: Vec<I::Item>,
    o: core::iter::Filter<I, P>,
    s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
    idx: thrust_models::model::Array<thrust_models::model::Int, thrust_models::model::Int>,
) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    P: FnMut(&I::Item) -> bool,
{
    I::produces(s0.0, s, o.0)
        && thrust_models::forall(|i: thrust_models::model::Int|
            !(0 <= i && i < visited.len())
                || (0 <= idx[i] && idx[i] < s.len() && visited[i] == s[idx[i]]))
        && thrust_models::forall(|i: thrust_models::model::Int, j: thrust_models::model::Int|
            !(0 <= i && i < j && j < visited.len()) || idx[i] < idx[j])
        && thrust_models::forall(|k: thrust_models::model::Int|
            !(0 <= k && k < s.len())
                || ((!thrust_models::exists(|j: thrust_models::model::Int|
                        0 <= j && j < visited.len() && idx[j] == k)
                    || thrust_macros::post!(thrust_models::model::Mut::new(s0.1, s0.1)(&s[k]), true))
                    && (thrust_models::exists(|j: thrust_models::model::Int|
                        0 <= j && j < visited.len() && idx[j] == k)
                    || !thrust_macros::post!(thrust_models::model::Mut::new(s0.1, s0.1)(&s[k]), true))))
}

// The witnesses of two steps join: the inner items concatenated, and the index maps joined with the
// second shifted past the first's inner items (Creusot's `Mapping`, here `Array::from_fn`).
#[thrust_macros::lemma]
#[thrust_macros::ensures(thrust_models::forall(|sab: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>|
    thrust_models::forall(|sbc: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>|
    thrust_models::forall(|fab: thrust_models::model::Array<thrust_models::model::Int, thrust_models::model::Int>|
    thrust_models::forall(|fbc: thrust_models::model::Array<thrust_models::model::Int, thrust_models::model::Int>|
        !(_iter_spec_filter_closure::<I, P>()
            && thrust_macros::hist_inv!(a.1, b.1)
            && thrust_macros::hist_inv!(b.1, c.1)
            && _iter_spec_filter_produces_at::<I, P>(a, ab, b, sab, fab)
            && _iter_spec_filter_produces_at::<I, P>(b, bc, c, sbc, fbc))
        || (thrust_macros::hist_inv!(a.1, c.1)
            && _iter_spec_filter_produces_at::<I, P>(a, ab.concat(bc), c, sab.concat(sbc),
                thrust_models::model::Array::<thrust_models::model::Int, thrust_models::model::Int>::from_fn(
                    |i: thrust_models::model::Int| if i < ab.len() { fab[i] } else { fbc[i - ab.len()] + sab.len() }))))))))]
fn _iter_spec_filter_trans_at<I, P>(
    a: thrust_models::Ghost<core::iter::Filter<I, P>>,
    ab: thrust_models::Ghost<thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>>,
    b: thrust_models::Ghost<core::iter::Filter<I, P>>,
    bc: thrust_models::Ghost<thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>>,
    c: thrust_models::Ghost<core::iter::Filter<I, P>>,
)
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    P: FnMut(&I::Item) -> bool,
{
}

#[thrust_macros::context]
impl<I, P> IteratorSpec for core::iter::Filter<I, P>
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    P: FnMut(&I::Item) -> bool,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        I::inv(self.0) && _iter_spec_filter_closure::<I, P>()
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<I::Item>, o: Self) -> bool {
        !_iter_spec_filter_closure::<I, P>()
            || (thrust_macros::hist_inv!(self.1, o.1)
                && thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                          idx: thrust_models::model::Array<thrust_models::model::Int, thrust_models::model::Int>|
                    _iter_spec_filter_produces_at::<I, P>(self, visited, o, s, idx)))
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                               e: <I as thrust_models::Model>::Ty,
                               e2: <I as thrust_models::Model>::Ty|
            I::produces((*self).0, s, e)
                && I::completed(thrust_models::model::Mut::new(e, e2))
                && thrust_models::forall(|k: thrust_models::model::Int|
                    !(0 <= k && k < s.len())
                        || thrust_macros::post!(thrust_models::model::Mut::new((*self).1, (!self).1)(&s[k]), false)))
            && (*self).1 == (!self).1
    }

    // `fold` folds the inner iterator, and `count` sums a `Map` of it (core/src/iter/adapters/filter.rs).
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                               e: <I as thrust_models::Model>::Ty,
                               e2: <I as thrust_models::Model>::Ty|
            I::produces((*self).0, s, e)
                && I::fold_completed(thrust_models::model::Mut::new(e, e2))
                && thrust_models::forall(|k: thrust_models::model::Int|
                    !(0 <= k && k < s.len())
                        || thrust_macros::post!(thrust_models::model::Mut::new((*self).1, (!self).1)(&s[k]), false)))
            && (*self).1 == (!self).1
    }

    fn produces_refl(a: &Self) {}

    // By `_iter_spec_filter_trans_at`: the witnesses of the two steps join.
    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
        let ga = thrust_macros::ghost!(|a: &Self| -> Self { *a });
        let gb = thrust_macros::ghost!(|b: &Self| -> Self { *b });
        let gc = thrust_macros::ghost!(|c: &Self| -> Self { *c });
        let gab = thrust_macros::ghost!(|ab: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>| -> thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty> { ab });
        let gbc = thrust_macros::ghost!(|bc: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>| -> thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty> { bc });
        thrust_macros::use_lemma!(_iter_spec_filter_trans_at::<I, P>(ga, gab, gb, gbc, gc));
        // Keeps the parameters live at the snapshots above.
        let _live = (a, &ab, b, &bc, c);
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(_iter_spec_filter_closure::<I, P>())]
#[thrust_macros::ensures(result.0 == it && result.1 == p)]
fn _extern_spec_iterator_filter<I, P>(it: I, p: P) -> core::iter::Filter<I, P>
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          P: FnMut(&I::Item) -> bool
{
    <I as std::iter::Iterator>::filter(it, p)
}

// `Chain` hands out the first iterator's items, drops that iterator once it completes, then hands
// out the second's (std's `Chain::next`). Creusot has no `Chain`; the form follows its `Fuse` for
// the dropped iterator and its `Zip` for the two parts of the produced sequence.
// `_iter_spec_chain_second` is what the second iterator contributes.
#[thrust_macros::predicate]
fn _iter_spec_chain_second<B>(
    b: Option<B>,
    ys: thrust_models::model::Seq<<B::Item as thrust_models::Model>::Ty>,
    b2: Option<B>,
) -> bool
where
    B: IteratorSpec,
    B::Item: thrust_models::Model,
{
    (b == None && ys.len() == 0 && b2 == None)
        || thrust_models::exists(|x: <B as thrust_models::Model>::Ty, x2: <B as thrust_models::Model>::Ty|
            b == Some(x) && b2 == Some(x2) && B::produces(x, ys, x2))
}

// The three ways `Chain` produces a sequence: the first iterator is gone and the second produces it,
// the first produces it and stays, or the first produces a part and completes, and the second produces
// the rest.
#[thrust_macros::predicate]
fn _iter_spec_chain_second_only<A, B>(
    s: core::iter::Chain<A, B>,
    visited: thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>,
    o: core::iter::Chain<A, B>,
) -> bool
where
    A: IteratorSpec,
    B: IteratorSpec<Item = A::Item>,
    A::Item: thrust_models::Model,
{
    s.0 == None && o.0 == None && _iter_spec_chain_second::<B>(s.1, visited, o.1)
}

#[thrust_macros::predicate]
fn _iter_spec_chain_first_stays<A, B>(
    s: core::iter::Chain<A, B>,
    visited: thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>,
    o: core::iter::Chain<A, B>,
) -> bool
where
    A: IteratorSpec,
    B: IteratorSpec<Item = A::Item>,
    A::Item: thrust_models::Model,
{
    thrust_models::exists(|x: <A as thrust_models::Model>::Ty, x2: <A as thrust_models::Model>::Ty|
        s.0 == Some(x) && o.0 == Some(x2) && A::produces(x, visited, x2) && o.1 == s.1)
}

#[thrust_macros::predicate]
fn _iter_spec_chain_first_ends<A, B>(
    s: core::iter::Chain<A, B>,
    visited: thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>,
    o: core::iter::Chain<A, B>,
) -> bool
where
    A: IteratorSpec,
    B: IteratorSpec<Item = A::Item>,
    A::Item: thrust_models::Model,
{
    thrust_models::exists(|x: <A as thrust_models::Model>::Ty,
                          x2: <A as thrust_models::Model>::Ty,
                          x3: <A as thrust_models::Model>::Ty,
                          xs: thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>,
                          ys: thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>|
        s.0 == Some(x)
            && o.0 == None
            && visited == xs.concat(ys)
            && A::produces(x, xs, x2)
            && A::completed(thrust_models::model::Mut::new(x2, x3))
            && _iter_spec_chain_second::<B>(s.1, ys, o.1))
}

// What the second iterator contributes composes: B's law, by cases on whether it is still there.
#[thrust_macros::lemma]
#[thrust_macros::ensures(_iter_spec_chain_second::<B>(b1, ys, b2) && _iter_spec_chain_second::<B>(b2, zs, b3)
    ==> _iter_spec_chain_second::<B>(b1, ys.concat(zs), b3))]
fn _iter_spec_chain_second_trans<B>(
    b1: thrust_models::Ghost<Option<B>>,
    ys: thrust_models::Ghost<thrust_models::model::Seq<<B::Item as thrust_models::Model>::Ty>>,
    b2: thrust_models::Ghost<Option<B>>,
    zs: thrust_models::Ghost<thrust_models::model::Seq<<B::Item as thrust_models::Model>::Ty>>,
    b3: thrust_models::Ghost<Option<B>>,
)
where
    B: IteratorSpec,
    B::Item: thrust_models::Model,
{
}

// The cases of `Chain`'s `produces_trans`; the other pairs are ruled out by which iterator is still there.
#[thrust_macros::lemma]
#[thrust_macros::ensures(
    (_iter_spec_chain_second_only::<A, B>(a, ab, b) && _iter_spec_chain_second_only::<A, B>(b, bc, c)
        ==> _iter_spec_chain_second_only::<A, B>(a, ab.concat(bc), c))
    && (_iter_spec_chain_first_stays::<A, B>(a, ab, b) && _iter_spec_chain_first_stays::<A, B>(b, bc, c)
        ==> _iter_spec_chain_first_stays::<A, B>(a, ab.concat(bc), c))
    && (_iter_spec_chain_first_stays::<A, B>(a, ab, b) && _iter_spec_chain_first_ends::<A, B>(b, bc, c)
        ==> _iter_spec_chain_first_ends::<A, B>(a, ab.concat(bc), c))
    && (_iter_spec_chain_first_ends::<A, B>(a, ab, b) && _iter_spec_chain_second_only::<A, B>(b, bc, c)
        ==> _iter_spec_chain_first_ends::<A, B>(a, ab.concat(bc), c))
)]
fn _iter_spec_chain_trans_cases<A, B>(
    a: thrust_models::Ghost<core::iter::Chain<A, B>>,
    ab: thrust_models::Ghost<thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>>,
    b: thrust_models::Ghost<core::iter::Chain<A, B>>,
    bc: thrust_models::Ghost<thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>>,
    c: thrust_models::Ghost<core::iter::Chain<A, B>>,
)
where
    A: IteratorSpec,
    B: IteratorSpec<Item = A::Item>,
    A::Item: thrust_models::Model,
{
}

#[thrust_macros::context]
impl<A, B> IteratorSpec for core::iter::Chain<A, B>
where
    A: IteratorSpec,
    B: IteratorSpec<Item = A::Item>,
    A::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        thrust_models::forall(|x: <A as thrust_models::Model>::Ty| self.0 != Some(x) || A::inv(x))
            && thrust_models::forall(|y: <B as thrust_models::Model>::Ty| self.1 != Some(y) || B::inv(y))
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<A::Item>, o: Self) -> bool {
        _iter_spec_chain_second_only::<A, B>(self, visited, o)
            || _iter_spec_chain_first_stays::<A, B>(self, visited, o)
            || _iter_spec_chain_first_ends::<A, B>(self, visited, o)
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        ((*self).0 == None
            || thrust_models::exists(|x: <A as thrust_models::Model>::Ty, x2: <A as thrust_models::Model>::Ty|
                (*self).0 == Some(x) && A::completed(thrust_models::model::Mut::new(x, x2))))
            && (!self).0 == None
            && (((*self).1 == None && (!self).1 == None)
                || thrust_models::exists(|y: <B as thrust_models::Model>::Ty, y2: <B as thrust_models::Model>::Ty|
                    (*self).1 == Some(y) && (!self).1 == Some(y2) && B::completed(thrust_models::model::Mut::new(y, y2))))
    }

    // `fold` folds the first iterator and then the second, and `count` counts each
    // (core/src/iter/adapters/chain.rs); neither drops the first.
    #[thrust_macros::predicate]
    fn fold_completed(&mut self) -> bool {
        (((*self).0 == None && (!self).0 == None)
            || thrust_models::exists(|x: <A as thrust_models::Model>::Ty, x2: <A as thrust_models::Model>::Ty|
                (*self).0 == Some(x) && (!self).0 == Some(x2) && A::fold_completed(thrust_models::model::Mut::new(x, x2))))
            && (((*self).1 == None && (!self).1 == None)
                || thrust_models::exists(|y: <B as thrust_models::Model>::Ty, y2: <B as thrust_models::Model>::Ty|
                    (*self).1 == Some(y) && (!self).1 == Some(y2) && B::fold_completed(thrust_models::model::Mut::new(y, y2))))
    }

    fn produces_refl(a: &Self) {}

    // By the cases of `_iter_spec_chain_trans_cases`: the two steps leave the first iterator in place
    // or not, and what the second iterator contributes composes by `_iter_spec_chain_second_trans`.
    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
        let ga = thrust_macros::ghost!(|a: &Self| -> Self { *a });
        let gb = thrust_macros::ghost!(|b: &Self| -> Self { *b });
        let gc = thrust_macros::ghost!(|c: &Self| -> Self { *c });
        let gab = thrust_macros::ghost!(|ab: thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>| -> thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty> { ab });
        let gbc = thrust_macros::ghost!(|bc: thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty>| -> thrust_models::model::Seq<<A::Item as thrust_models::Model>::Ty> { bc });
        thrust_macros::use_lemma!(_iter_spec_chain_trans_cases::<A, B>(ga, gab, gb, gbc, gc));
        // Keeps the parameters live at the snapshots above.
        let _live = (a, &ab, b, &bc, c);
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    result.0 == Some(it)
        && thrust_models::exists(|y: <U::IntoIter as thrust_models::Model>::Ty|
            result.1 == Some(y) && U::into_iter_is(other, y))
)]
fn _extern_spec_iterator_chain<I, U>(it: I, other: U) -> core::iter::Chain<I, U::IntoIter>
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          U: IntoIteratorSpec<Item = I::Item>,
          U::IntoIter: IteratorSpec<Item = I::Item>
{
    <I as std::iter::Iterator>::chain(it, other)
}

// Creusot's `&mut I` (creusot-std src/std/iter.rs): stepping the reference steps the iterator it
// points to, whose final value stays that of the reference. Unlike Creusot's, `completed` relates
// the referent before and after this call, not to its value when the reference dies, which a later
// write through the reference can still change.
#[thrust_macros::context]
impl<'a, I> IteratorSpec for &'a mut I
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        I::inv(*self)
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<I::Item>, o: Self) -> bool {
        I::produces(*self, visited, *o) && !self == !o
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        I::completed(thrust_models::model::Mut::new(*(*self), *(!self))) && !(*self) == !(!self)
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        b: &Self,
        bc: thrust_models::model::Seq<<Self::Item as thrust_models::Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == it)]
fn _extern_spec_iterator_by_ref<'a, I>(it: &'a mut I) -> &'a mut I
    where I: IteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::by_ref(it)
}

// `count` is the number of items produced up to completion. std adds with the checked crate's
// overflow checks, so the count wraps without them; as Creusot's `enumerate` does, the
// precondition bounds what the iterator can produce.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(it)
        && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  i: <I as thrust_models::Model>::Ty|
            I::produces(it, s, i) ==> s.len() <= <usize>::MAX)
)]
#[thrust_macros::ensures(
    thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                           done: <I as thrust_models::Model>::Ty,
                           fin: <I as thrust_models::Model>::Ty|
        I::produces(it, s, done)
            && I::fold_completed(thrust_models::model::Mut::new(done, fin))
            && result == s.len())
)]
fn _extern_spec_iterator_count<I>(it: I) -> usize
    where I: IteratorSpec,
          I::Item: thrust_models::Model
{
    <I as std::iter::Iterator>::count(it)
}

// `fold` runs the closure along what the iterator produces up to its completion: the closure's
// states `fs` and the accumulators `accs` along the items `s` form a chain in which each step is
// a call's postcondition, in the form of Creusot's `Map` (creusot-std src/std/iter/map.rs).
// tests/ui/pass/creusot/generic/std/fold_map.rs verifies std's body of `fold` against this
// contract.
#[thrust_macros::predicate]
fn _iter_spec_fold_chain<I, B, F>(
    iter: I,
    init: B,
    f: F,
    s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
    it: I,
    accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
    fs: thrust_models::model::Seq<F>,
) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    F: FnMut(B, I::Item) -> B,
{
    I::produces(iter, s, it)
        && accs.len() == s.len() + 1
        && fs.len() == s.len() + 1
        && accs[0] == init
        && fs[0] == f
        && thrust_macros::hist_inv!(f, fs[s.len()])
        && thrust_models::forall(|k: thrust_models::model::Int| !(0 <= k && k < s.len())
            || (thrust_macros::hist_inv!(f, fs[k])
                && thrust_macros::post!(thrust_models::model::Mut::new(fs[k], fs[k + 1])(accs[k], s[k]), accs[k + 1])))
}

// Where `fold` ends: `fold_completed`. `Iterator`'s default `fold`, which the conformance check
// transcribes, runs only for an iterator that does not override `fold`, and that iterator's
// `fold_completed` is its default, `completed`; `fold_completed` of a generic `I` is not linked to
// `completed` by any law, so under `cfg(thrust_std_conformance)` the check states `completed`.
// That the two agree for such iterators is an argued step, not a checked one.
#[cfg(not(thrust_std_conformance))]
#[thrust_macros::predicate]
fn _iter_spec_fold_end<I>(it: &mut I) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
{
    I::fold_completed(it)
}

#[cfg(thrust_std_conformance)]
#[thrust_macros::predicate]
fn _iter_spec_fold_end<I>(it: &mut I) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
{
    I::completed(it)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(it)
        && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>,
                                  x: <I::Item as thrust_models::Model>::Ty,
                                  it2: <I as thrust_models::Model>::Ty|
            (_iter_spec_fold_chain::<I, B, F>(it, init, f, s, it1, accs, fs)
                && I::produces(it1, thrust_models::model::Seq::singleton(x), it2))
                ==> thrust_macros::pre!(fs[s.len()](accs[s.len()], x)))
)]
#[thrust_macros::ensures(
    thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                           it1: <I as thrust_models::Model>::Ty,
                           accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                           fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>,
                           it2: <I as thrust_models::Model>::Ty|
        _iter_spec_fold_chain::<I, B, F>(it, init, f, s, it1, accs, fs)
            && accs[s.len()] == result
            && _iter_spec_fold_end::<I>(thrust_models::model::Mut::new(it1, it2)))
)]
fn _extern_spec_iterator_fold<I, B, F>(it: I, init: B, f: F) -> B
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          B: thrust_models::Model,
          F: FnMut(B, I::Item) -> B
{
    thrust_std_target!(
        <I as std::iter::Iterator>::fold(it, init, f),
        <crate::std_transcriptions::StdBodies as crate::std_transcriptions::IteratorFoldMethods<I, B, F>>::iterator_fold(it, init, f)
    )
}

// `try_fold` at `Option<B>`: the chain of `fold` with each step's result `Some(accs[k + 1])`, in the
// form of tests/ui/pass/creusot/generic/std/try_fold_map.rs, which verifies std's body of `try_fold`
// against it. The result is `Some` of the last accumulator once the iterator is completed, or `None`
// where the closure returned it on an item, after which the iterator has produced that item and no
// more. An iterator's own `try_fold` is not checked and is assumed to step it as `next` does.
#[thrust_macros::predicate]
fn _iter_spec_try_fold_chain<I, B, F>(
    iter: I,
    init: B,
    f: F,
    s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
    it: I,
    accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
    fs: thrust_models::model::Seq<F>,
) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    F: FnMut(B, I::Item) -> Option<B>,
{
    I::produces(iter, s, it)
        && accs.len() == s.len() + 1
        && fs.len() == s.len() + 1
        && accs[0] == init
        && fs[0] == f
        && thrust_macros::hist_inv!(f, fs[s.len()])
        && thrust_models::forall(|k: thrust_models::model::Int| !(0 <= k && k < s.len())
            || (thrust_macros::hist_inv!(f, fs[k])
                && thrust_macros::post!(thrust_models::model::Mut::new(fs[k], fs[k + 1])(accs[k], s[k]), Some(accs[k + 1]))))
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(*it)
        && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>,
                                  x: <I::Item as thrust_models::Model>::Ty,
                                  it2: <I as thrust_models::Model>::Ty|
            (_iter_spec_try_fold_chain::<I, B, F>(*it, init, f, s, it1, accs, fs)
                && I::produces(it1, thrust_models::model::Seq::singleton(x), it2))
                ==> thrust_macros::pre!(fs[s.len()](accs[s.len()], x)))
)]
#[thrust_macros::ensures(
    thrust_models::forall(|r: <B as thrust_models::Model>::Ty|
        !(result == Some(r))
            || thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                      it1: <I as thrust_models::Model>::Ty,
                                      accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                                      fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>|
                _iter_spec_try_fold_chain::<I, B, F>(*it, init, f, s, it1, accs, fs)
                    && accs[s.len()] == r
                    && I::completed(thrust_models::model::Mut::new(it1, !it))))
)]
#[thrust_macros::ensures(
    !(result == None)
        || thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>,
                                  x: <I::Item as thrust_models::Model>::Ty,
                                  g: thrust_models::model::Closure<F>|
            _iter_spec_try_fold_chain::<I, B, F>(*it, init, f, s, it1, accs, fs)
                && I::produces(it1, thrust_models::model::Seq::singleton(x), !it)
                && thrust_macros::post!(thrust_models::model::Mut::new(fs[s.len()], g)(accs[s.len()], x), None::<<B as thrust_models::Model>::Ty>))
)]
fn _extern_spec_iterator_try_fold_option<I, B, F>(it: &mut I, init: B, f: F) -> Option<B>
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          B: thrust_models::Model,
          F: FnMut(B, I::Item) -> Option<B>
{
    thrust_std_target!(
        <I as std::iter::Iterator>::try_fold::<B, F, Option<B>>(it, init, f),
        <crate::std_transcriptions::StdBodies as crate::std_transcriptions::IteratorTryFoldMethods<I, B, F>>::iterator_try_fold(it, init, f)
    )
}

// `try_fold` at `ControlFlow<C, B>`: the chain of the `Option` form above with each step's result
// `Continue(accs[k + 1])`. The result is `Continue` of the last accumulator once the iterator is
// completed, or `Break(c)` where the closure returned it on an item, after which the iterator has
// produced that item and no more.
#[thrust_macros::predicate]
fn _iter_spec_try_fold_control_flow_chain<I, B, C, F>(
    iter: I,
    init: B,
    f: F,
    s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
    it: I,
    accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
    fs: thrust_models::model::Seq<F>,
) -> bool
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
    B: thrust_models::Model,
    C: thrust_models::Model,
    F: FnMut(B, I::Item) -> std::ops::ControlFlow<C, B>,
{
    I::produces(iter, s, it)
        && accs.len() == s.len() + 1
        && fs.len() == s.len() + 1
        && accs[0] == init
        && fs[0] == f
        && thrust_macros::hist_inv!(f, fs[s.len()])
        && thrust_models::forall(|k: thrust_models::model::Int| !(0 <= k && k < s.len())
            || (thrust_macros::hist_inv!(f, fs[k])
                && thrust_macros::post!(thrust_models::model::Mut::new(fs[k], fs[k + 1])(accs[k], s[k]), std::ops::ControlFlow::<<C as thrust_models::Model>::Ty, <B as thrust_models::Model>::Ty>::Continue(accs[k + 1]))))
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    I::inv(*it)
        && thrust_models::forall(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                  it1: <I as thrust_models::Model>::Ty,
                                  accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                                  fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>,
                                  x: <I::Item as thrust_models::Model>::Ty,
                                  it2: <I as thrust_models::Model>::Ty|
            (_iter_spec_try_fold_control_flow_chain::<I, B, C, F>(*it, init, f, s, it1, accs, fs)
                && I::produces(it1, thrust_models::model::Seq::singleton(x), it2))
                ==> thrust_macros::pre!(fs[s.len()](accs[s.len()], x)))
)]
#[thrust_macros::ensures(I::inv(!it))]
#[thrust_macros::ensures(
    thrust_models::forall(|r: <B as thrust_models::Model>::Ty|
        !(result == std::ops::ControlFlow::Continue(r))
            || thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                      it1: <I as thrust_models::Model>::Ty,
                                      accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                                      fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>|
                _iter_spec_try_fold_control_flow_chain::<I, B, C, F>(*it, init, f, s, it1, accs, fs)
                    && accs[s.len()] == r
                    && I::completed(thrust_models::model::Mut::new(it1, !it))))
)]
#[thrust_macros::ensures(
    thrust_models::forall(|c: <C as thrust_models::Model>::Ty|
        !(result == std::ops::ControlFlow::Break(c))
            || thrust_models::exists(|s: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                                      it1: <I as thrust_models::Model>::Ty,
                                      accs: thrust_models::model::Seq<<B as thrust_models::Model>::Ty>,
                                      fs: thrust_models::model::Seq<thrust_models::model::Closure<F>>,
                                      x: <I::Item as thrust_models::Model>::Ty,
                                      g: thrust_models::model::Closure<F>|
                _iter_spec_try_fold_control_flow_chain::<I, B, C, F>(*it, init, f, s, it1, accs, fs)
                    && I::produces(it1, thrust_models::model::Seq::singleton(x), !it)
                    && thrust_macros::post!(thrust_models::model::Mut::new(fs[s.len()], g)(accs[s.len()], x), std::ops::ControlFlow::<<C as thrust_models::Model>::Ty, <B as thrust_models::Model>::Ty>::Break(c))))
)]
fn _extern_spec_iterator_try_fold_control_flow<I, B, C, F>(it: &mut I, init: B, f: F) -> std::ops::ControlFlow<C, B>
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          B: thrust_models::Model,
          C: thrust_models::Model,
          F: FnMut(B, I::Item) -> std::ops::ControlFlow<C, B>
{
    thrust_std_target!(
        <I as std::iter::Iterator>::try_fold::<B, F, std::ops::ControlFlow<C, B>>(it, init, f),
        <crate::std_transcriptions::StdBodies as crate::std_transcriptions::IteratorTryFoldControlFlowMethods<I, B, C, F>>::iterator_try_fold(it, init, f)
    )
}

// `into_iter` is specified once, through `into_iter_is`; a type gets an `into_iter` by
// implementing the trait. An iterator is its own `into_iter`.
#[thrust::crate_types_only]
#[thrust_macros::context]
trait IntoIteratorSpec: std::iter::IntoIterator + thrust_models::Model
where
    Self::IntoIter: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn into_iter_is(self, it: Self::IntoIter) -> bool;
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(I::into_iter_is(it, result))]
fn _extern_spec_into_iterator_into_iter<I>(it: I) -> I::IntoIter
    where I: IntoIteratorSpec,
          I::IntoIter: thrust_models::Model
{
    <I as std::iter::IntoIterator>::into_iter(it)
}

// `for` calls `into_iter` on the iterator it is given, which std's blanket
// `impl<I: Iterator> IntoIterator for I` defines as the identity (Creusot states the same,
// creusot-std/src/std/iter.rs).
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == it)]
fn _extern_spec_iterator_into_iter<I>(it: I) -> I
    where I: std::iter::Iterator + thrust_models::Model
{
    <I as std::iter::IntoIterator>::into_iter(it)
}

#[thrust_macros::context]
impl<I> IntoIteratorSpec for I
where
    I: IteratorSpec,
    I::Item: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn into_iter_is(self, it: Self) -> bool {
        self == it
    }
}

#[thrust_macros::context]
impl<T> IntoIteratorSpec for Vec<T>
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn into_iter_is(self, it: std::vec::IntoIter<T>) -> bool {
        it.0 == self && it.1 == 0 && <std::vec::IntoIter<T> as IteratorSpec>::inv(it)
    }
}

#[thrust_macros::context]
impl<'a, T> IntoIteratorSpec for &'a Vec<T>
where
    T: thrust_models::Model + 'a,
{
    #[thrust_macros::predicate]
    fn into_iter_is(self, it: core::slice::Iter<'a, T>) -> bool {
        it.0 == *self && it.1 == 0 && <core::slice::Iter<'a, T> as IteratorSpec>::inv(it)
    }
}

#[thrust_macros::context]
impl<'a, T> IntoIteratorSpec for &'a mut Vec<T>
where
    T: thrust_models::Model + 'a,
{
    #[thrust_macros::predicate]
    fn into_iter_is(self, it: core::slice::IterMut<'a, T>) -> bool {
        it.0 == *self && !it.1 == !self && it.2 == 0 && (!self).len() == (*self).len()
            && <core::slice::IterMut<'a, T> as IteratorSpec>::inv(it)
    }
}

#[thrust_macros::context]
impl<'a, T> IntoIteratorSpec for &'a [T]
where
    T: thrust_models::Model + 'a,
{
    #[thrust_macros::predicate]
    fn into_iter_is(self, it: core::slice::Iter<'a, T>) -> bool {
        it.0 == *self && it.1 == 0 && <core::slice::Iter<'a, T> as IteratorSpec>::inv(it)
    }
}

#[thrust_macros::context]
impl<'a, T> IntoIteratorSpec for &'a mut [T]
where
    T: thrust_models::Model + 'a,
{
    #[thrust_macros::predicate]
    fn into_iter_is(self, it: core::slice::IterMut<'a, T>) -> bool {
        it.0 == *self && !it.1 == !self && it.2 == 0 && (!self).len() == (*self).len()
            && <core::slice::IterMut<'a, T> as IteratorSpec>::inv(it)
    }
}

#[thrust_macros::context]
impl<T> IntoIteratorSpec for Option<T>
where
    T: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn into_iter_is(self, it: core::option::IntoIter<T>) -> bool {
        it == self
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(A::into_iter_is(a, result.0) && B::into_iter_is(b, result.1))]
fn _extern_spec_iterator_zip<A, B>(a: A, b: B) -> core::iter::Zip<A::IntoIter, B::IntoIter>
    where A: IntoIteratorSpec,
          B: IntoIteratorSpec,
          A::IntoIter: IteratorSpec,
          B::IntoIter: IteratorSpec,
          A::Item: thrust_models::Model,
          B::Item: thrust_models::Model
{
    std::iter::zip(a, b)
}

// `vec![elem; n]` expands to a call to this function.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    result.len() == n
        && thrust_models::forall(|i: thrust_models::model::Int| (0 <= i && i < n) ==> result[i] == elem)
)]
fn _extern_spec_vec_from_elem<T>(elem: T, n: usize) -> Vec<T>
    where T: thrust_models::Model + Clone
{
    std::vec::from_elem(elem, n)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(at <= (*vec).len())]
#[thrust_macros::ensures(
    !vec == (*vec).subsequence(0, at) && result == (*vec).subsequence(at, (*vec).len())
)]
fn _extern_spec_vec_split_off<T>(vec: &mut Vec<T>, at: usize) -> Vec<T>
    where T: thrust_models::Model
{
    Vec::split_off(vec, at)
}

// `Vec::insert` panics when `index > len`, as Verus's contract requires; Creusot's states the same
// elements one by one and has no precondition.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(index <= (*vec).len())]
#[thrust_macros::ensures(
    !vec == (*vec).subsequence(0, index).push(element).concat((*vec).subsequence(index, (*vec).len()))
)]
fn _extern_spec_vec_insert<T>(vec: &mut Vec<T>, index: usize, element: T)
    where T: thrust_models::Model
{
    Vec::insert(vec, index, element)
}

// Creusot's `Vec::extend` and `FromIterator::from_iter` (creusot-std src/std/vec.rs, whose
// `from_iter_post` is `prod == res@`, and src/std/iter.rs): the iterator runs from what
// `into_iter` gives to completion, and what it produced is appended (`extend`) or is the vector
// (`from_iter`, `collect`). Each step is `next`, which requires `inv`. std runs `for_each`, that is `fold`, over a `TrustedLen`
// iterator (`SpecExtend`, `SpecFromIterNested` in alloc/src/vec) and `next` otherwise; `TrustedLen` has
// no spec trait yet, so these contracts allow either end.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    thrust_models::forall(|it: <I::IntoIter as thrust_models::Model>::Ty|
        I::into_iter_is(iter, it) ==> <I::IntoIter as IteratorSpec>::inv(it))
)]
#[thrust_macros::ensures(
    thrust_models::exists(|it: <I::IntoIter as thrust_models::Model>::Ty,
                           prod: thrust_models::model::Seq<<T as thrust_models::Model>::Ty>,
                           done: <I::IntoIter as thrust_models::Model>::Ty,
                           fin: <I::IntoIter as thrust_models::Model>::Ty|
        I::into_iter_is(iter, it)
            && <I::IntoIter as IteratorSpec>::produces(it, prod, done)
            && (<I::IntoIter as IteratorSpec>::completed(thrust_models::model::Mut::new(done, fin))
                || <I::IntoIter as IteratorSpec>::fold_completed(thrust_models::model::Mut::new(done, fin)))
            && !vec == (*vec).concat(prod))
)]
fn _extern_spec_vec_extend<T, I>(vec: &mut Vec<T>, iter: I)
    where T: thrust_models::Model,
          I: IntoIteratorSpec<Item = T>, I::IntoIter: IteratorSpec
{
    <Vec<T> as std::iter::Extend<T>>::extend(vec, iter)
}

// `FromIterator::from_iter` is specified once for every type, as Creusot does (creusot-std
// src/std/iter.rs, `FromIterator` and `FromIteratorSpec`): the iterator runs to completion and the
// result is what `from_iter_post` relates to the items it produced. Its bounds on `I` are premises
// of every crate impl of `from_iter`, which cannot state them itself (E0276).
#[thrust::crate_types_only]
#[thrust_macros::context]
trait FromIteratorSpec<A>: std::iter::FromIterator<A> + thrust_models::Model
where
    A: thrust_models::Model,
{
    #[thrust_macros::predicate]
    fn from_iter_post(prod: Vec<A>, res: Self) -> bool;
}

#[thrust_macros::context]
impl<T: thrust_models::Model> FromIteratorSpec<T> for Vec<T> {
    #[thrust_macros::predicate]
    fn from_iter_post(prod: Vec<T>, res: Self) -> bool {
        res == prod
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(
    thrust_models::forall(|it: <I::IntoIter as thrust_models::Model>::Ty|
        I::into_iter_is(iter, it) ==> <I::IntoIter as IteratorSpec>::inv(it))
)]
#[thrust_macros::ensures(
    thrust_models::exists(|it: <I::IntoIter as thrust_models::Model>::Ty,
                           prod: thrust_models::model::Seq<<A as thrust_models::Model>::Ty>,
                           done: <I::IntoIter as thrust_models::Model>::Ty,
                           fin: <I::IntoIter as thrust_models::Model>::Ty|
        I::into_iter_is(iter, it)
            && <I::IntoIter as IteratorSpec>::produces(it, prod, done)
            && (<I::IntoIter as IteratorSpec>::completed(thrust_models::model::Mut::new(done, fin))
                || <I::IntoIter as IteratorSpec>::fold_completed(thrust_models::model::Mut::new(done, fin)))
            && S::from_iter_post(prod, result))
)]
fn _extern_spec_from_iter<A, S, I>(iter: I) -> S
    where A: thrust_models::Model,
          S: FromIteratorSpec<A>,
          I: IntoIteratorSpec<Item = A>, I::IntoIter: IteratorSpec
{
    <S as std::iter::FromIterator<A>>::from_iter(iter)
}

// `Iterator::collect`, which std runs as `FromIterator::from_iter`, is specified once for every
// `B: FromIteratorSpec`, as Creusot does (creusot-std src/std/iter.rs, `collect`); that bound is a
// premise of a crate override of `collect`, which cannot state it.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(I::inv(it))]
#[thrust_macros::ensures(
    thrust_models::exists(|prod: thrust_models::model::Seq<<I::Item as thrust_models::Model>::Ty>,
                           done: <I as thrust_models::Model>::Ty,
                           fin: <I as thrust_models::Model>::Ty|
        I::produces(it, prod, done)
            && (I::completed(thrust_models::model::Mut::new(done, fin)) || I::fold_completed(thrust_models::model::Mut::new(done, fin)))
            && B::from_iter_post(prod, result))
)]
fn _extern_spec_iterator_collect<I, B>(it: I) -> B
    where I: IteratorSpec,
          I::Item: thrust_models::Model,
          B: FromIteratorSpec<I::Item>
{
    <I as std::iter::Iterator>::collect::<B>(it)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == *slice)]
fn _extern_spec_slice_into_vec<T>(slice: Box<[T]>) -> Vec<T> where T: thrust_models::Model {
    <[T]>::into_vec(slice)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == array)]
fn _extern_spec_array_into_vec<T, const N: usize>(array: [T; N]) -> Vec<T>
    where T: thrust_models::Model
{
    <[T; N] as Into<Vec<T>>>::into(array)
}

// TODO: The following specs of some trait methods are too restrictive; we should allow for a
//       per-impl spec once we can describe the spec of blanket impls.

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == (*x == *y))]
fn _extern_spec_partialeq_eq<T>(x: &T, y: &T) -> bool
  where T: thrust_models::Model + thrust_models::ModelEq + PartialEq
{
    PartialEq::eq(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == !(*x == *y))]
fn _extern_spec_partialeq_ne<T>(x: &T, y: &T) -> bool
  where T: thrust_models::Model + thrust_models::ModelEq + PartialEq
{
    PartialEq::ne(x, y)
}

// `&mut A` compares the current values, as Creusot's deep model of `&mut T` is that of `*self`.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == (**x == **y))]
fn _extern_spec_mut_ref_partialeq_eq<'a, 'b, A>(x: &&'a mut A, y: &&'b mut A) -> bool
  where A: thrust_models::Model + thrust_models::ModelEq + PartialEq
{
    <&'a mut A as PartialEq<&'b mut A>>::eq(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == !(**x == **y))]
fn _extern_spec_mut_ref_partialeq_ne<'a, 'b, A>(x: &&'a mut A, y: &&'b mut A) -> bool
  where A: thrust_models::Model + thrust_models::ModelEq + PartialEq
{
    <&'a mut A as PartialEq<&'b mut A>>::ne(x, y)
}

// Hashing has no model; the spec only records that hashing itself does not
// panic, which lets derived Hash impls be analyzed (they hash field by field).
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn _extern_spec_hash<T, H>(x: &T, state: &mut H)
  where T: std::hash::Hash + thrust_models::Model + ?Sized, H: std::hash::Hasher + thrust_models::Model
{
    std::hash::Hash::hash(x, state)
}

// `assert_receiver_is_total_eq` exists for the type check of `#[derive(Eq)]`: its default body and
// the derived one do nothing at run time.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn _extern_spec_assert_receiver_is_total_eq<T>(x: &T)
  where T: Eq + thrust_models::Model + ?Sized, T::Ty: PartialEq
{
    Eq::assert_receiver_is_total_eq(x)
}

// The hasher's `write*` methods are called by foreign `hash` impls, so a local hasher is checked
// against these.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn _extern_spec_hasher_write<H>(state: &mut H, bytes: &[u8])
  where H: std::hash::Hasher + thrust_models::Model
{
    std::hash::Hasher::write(state, bytes)
}

macro_rules! extern_spec_hasher_write_int {
    ($($spec:ident $method:ident $ty:ty,)*) => {
        $(
            #[thrust::extern_spec_fn]
            #[thrust_macros::requires(true)]
            #[thrust_macros::ensures(true)]
            fn $spec<H>(state: &mut H, i: $ty)
              where H: std::hash::Hasher + thrust_models::Model
            {
                std::hash::Hasher::$method(state, i)
            }
        )*
    };
}

extern_spec_hasher_write_int! {
    _extern_spec_hasher_write_u8 write_u8 u8,
    _extern_spec_hasher_write_u16 write_u16 u16,
    _extern_spec_hasher_write_u32 write_u32 u32,
    _extern_spec_hasher_write_u64 write_u64 u64,
    _extern_spec_hasher_write_u128 write_u128 u128,
    _extern_spec_hasher_write_usize write_usize usize,
    _extern_spec_hasher_write_i8 write_i8 i8,
    _extern_spec_hasher_write_i16 write_i16 i16,
    _extern_spec_hasher_write_i32 write_i32 i32,
    _extern_spec_hasher_write_i64 write_i64 i64,
    _extern_spec_hasher_write_i128 write_i128 i128,
    _extern_spec_hasher_write_isize write_isize isize,
}

// The default of a type with no default spec of its own is not modeled; the spec only records
// that constructing one does not panic, which lets derived Default impls be analyzed.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn _extern_spec_default<T>() -> T
  where T: Default + thrust_models::Model
{
    T::default()
}

macro_rules! extern_spec_default_int {
    ($($spec:ident $ty:ty,)*) => {
        $(
            #[thrust::extern_spec_fn]
            #[thrust_macros::requires(true)]
            #[thrust_macros::ensures(result == 0)]
            fn $spec() -> $ty {
                <$ty as Default>::default()
            }
        )*
    };
}

extern_spec_default_int! {
    _extern_spec_default_u8 u8,
    _extern_spec_default_u16 u16,
    _extern_spec_default_u32 u32,
    _extern_spec_default_u64 u64,
    _extern_spec_default_u128 u128,
    _extern_spec_default_usize usize,
    _extern_spec_default_i8 i8,
    _extern_spec_default_i16 i16,
    _extern_spec_default_i32 i32,
    _extern_spec_default_i64 i64,
    _extern_spec_default_i128 i128,
    _extern_spec_default_isize isize,
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == None)]
fn _extern_spec_option_default<T>() -> Option<T>
  where T: thrust_models::Model
{
    <Option<T> as Default>::default()
}

// Values are modeled purely, so a clone is the same value in the model.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == *x)]
fn _extern_spec_clone<T>(x: &T) -> T
  where T: thrust_models::Model + Clone
{
    Clone::clone(x)
}

// A type's invariant, Creusot's `Invariant`: a type implements it to have `invariant` required of
// each parameter of the type (or a reference to one) and ensured of each result and of each
// `&mut` parameter's final value, in every function's contract (`#[thrust::open_inv]` and
// `#[thrust::open_inv_result]` leave a parameter's or the result's out). A function's body may
// break it between its entry and its exits.
#[thrust_macros::context]
#[thrust::def::type_invariant]
trait Invariant: thrust_models::Model {
    #[thrust_macros::predicate]
    fn invariant(self) -> bool;
}

// Comparison is specified through `PartialOrdSpec`, which relates two values to the outcome of
// comparing them. A type gets the specs of `partial_cmp`, the comparison operators, `cmp`, `max`
// and `min` by implementing it, as Creusot's `OrdLogic` does with `cmp_log`; the relation must
// be functional, and `Ord` types must agree with `partial_cmp`, as std requires. A type with a
// derived `PartialOrd` and no impl has the derive's lexicographic order (`analyze::derive`).
#[thrust::crate_types_only]
#[thrust_macros::context]
#[thrust::def::partial_ord_spec]
trait PartialOrdSpec: PartialOrd + thrust_models::Model {
    #[thrust_macros::predicate]
    fn compares(self, other: Self, ord: Option<std::cmp::Ordering>) -> bool;

    #[thrust_macros::law]
    #[thrust_macros::requires(Self::compares(*a, *b, x) && Self::compares(*a, *b, y))]
    #[thrust_macros::ensures(x == y)]
    fn compares_functional(
        a: &Self,
        b: &Self,
        x: Option<std::cmp::Ordering>,
        y: Option<std::cmp::Ordering>,
    );
}

macro_rules! int_partial_ord_spec {
    ($T:ty) => {
        #[allow(warnings)]
        #[thrust_macros::context]
        impl PartialOrdSpec for $T {
            #[thrust_macros::predicate]
            fn compares(self, other: Self, ord: Option<std::cmp::Ordering>) -> bool {
                (self < other && ord == Some(std::cmp::Ordering::Less))
                    || (self == other && ord == Some(std::cmp::Ordering::Equal))
                    || (self > other && ord == Some(std::cmp::Ordering::Greater))
            }

            fn compares_functional(
                a: &Self,
                b: &Self,
                x: Option<std::cmp::Ordering>,
                y: Option<std::cmp::Ordering>,
            ) {
            }
        }
    };
}

int_partial_ord_spec!(isize);
int_partial_ord_spec!(i8);
int_partial_ord_spec!(i16);
int_partial_ord_spec!(i32);
int_partial_ord_spec!(i64);
int_partial_ord_spec!(i128);
int_partial_ord_spec!(usize);
int_partial_ord_spec!(u8);
int_partial_ord_spec!(u16);
int_partial_ord_spec!(u32);
int_partial_ord_spec!(u64);
int_partial_ord_spec!(u128);

// `&A` compares its referents.
#[thrust_macros::context]
impl<A> PartialOrdSpec for &A
where
    A: PartialOrdSpec,
{
    #[thrust_macros::predicate]
    fn compares(self, other: Self, ord: Option<std::cmp::Ordering>) -> bool {
        A::compares(*self, *other, ord)
    }

    fn compares_functional(
        a: &Self,
        b: &Self,
        x: Option<std::cmp::Ordering>,
        y: Option<std::cmp::Ordering>,
    ) {
    }
}

// `Option<A>` orders `None` below every `Some`, and two `Some`s by their contents (the derived
// order).
#[thrust_macros::context]
impl<A> PartialOrdSpec for Option<A>
where
    A: PartialOrdSpec,
{
    #[thrust_macros::predicate]
    fn compares(self, other: Self, ord: Option<std::cmp::Ordering>) -> bool {
        (self == None && other == None && ord == Some(std::cmp::Ordering::Equal))
            || (self == None && other != None && ord == Some(std::cmp::Ordering::Less))
            || (self != None && other == None && ord == Some(std::cmp::Ordering::Greater))
            || thrust_models::exists(|a: A::Ty, b: A::Ty|
                self == Some(a) && other == Some(b) && A::compares(a, b, ord))
    }

    fn compares_functional(
        a: &Self,
        b: &Self,
        x: Option<std::cmp::Ordering>,
        y: Option<std::cmp::Ordering>,
    ) {
    }
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(T::compares(*x, *y, result))]
fn _extern_spec_partialord_partial_cmp<T>(x: &T, y: &T) -> Option<std::cmp::Ordering>
    where T: PartialOrdSpec
{
    PartialOrd::partial_cmp(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((result ==> T::compares(*x, *y, Some(std::cmp::Ordering::Less))) && (T::compares(*x, *y, Some(std::cmp::Ordering::Less)) ==> result))]
fn _extern_spec_partialord_lt<T>(x: &T, y: &T) -> bool
    where T: PartialOrdSpec
{
    PartialOrd::lt(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((result ==> T::compares(*x, *y, Some(std::cmp::Ordering::Less)) || T::compares(*x, *y, Some(std::cmp::Ordering::Equal))) && ((T::compares(*x, *y, Some(std::cmp::Ordering::Less)) || T::compares(*x, *y, Some(std::cmp::Ordering::Equal))) ==> result))]
fn _extern_spec_partialord_le<T>(x: &T, y: &T) -> bool
    where T: PartialOrdSpec
{
    PartialOrd::le(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((result ==> T::compares(*x, *y, Some(std::cmp::Ordering::Greater))) && (T::compares(*x, *y, Some(std::cmp::Ordering::Greater)) ==> result))]
fn _extern_spec_partialord_gt<T>(x: &T, y: &T) -> bool
    where T: PartialOrdSpec
{
    PartialOrd::gt(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures((result ==> T::compares(*x, *y, Some(std::cmp::Ordering::Greater)) || T::compares(*x, *y, Some(std::cmp::Ordering::Equal))) && ((T::compares(*x, *y, Some(std::cmp::Ordering::Greater)) || T::compares(*x, *y, Some(std::cmp::Ordering::Equal))) ==> result))]
fn _extern_spec_partialord_ge<T>(x: &T, y: &T) -> bool
    where T: PartialOrdSpec
{
    PartialOrd::ge(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(T::compares(*x, *y, Some(result)))]
fn _extern_spec_ord_cmp<T>(x: &T, y: &T) -> std::cmp::Ordering
    where T: Ord + PartialOrdSpec
{
    Ord::cmp(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (T::compares(x, y, Some(std::cmp::Ordering::Greater)) ==> result == x) && (!T::compares(x, y, Some(std::cmp::Ordering::Greater)) ==> result == y)
)]
fn _extern_spec_ord_max<T>(x: T, y: T) -> T
    where T: Ord + PartialOrdSpec
{
    Ord::max(x, y)
}

#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (T::compares(x, y, Some(std::cmp::Ordering::Greater)) ==> result == y) && (!T::compares(x, y, Some(std::cmp::Ordering::Greater)) ==> result == x)
)]
fn _extern_spec_ord_min<T>(x: T, y: T) -> T
    where T: Ord + PartialOrdSpec
{
    Ord::min(x, y)
}
