//! Expansion of `#[thrust_macros::context]`.
//!
//! Makes the enclosing context available to the specifications written inside an item.
//!
//! On a function, every `thrust_macros::invariant!(...)`, `thrust_macros::partial_invariant!(...)`,
//! `thrust_macros::proof_assert!(...)`, `thrust_macros::assume!(...)`,
//! `thrust_macros::ghost!(...)`, `thrust_macros::choose!(...)` and `thrust_macros::closure!(...)`
//! in the body is rewritten into its context-carrying counterpart, carrying the host signature
//! and, for a method, the enclosing `impl`/`trait` header, so a formula may refer to generic- and `Self`-typed variables that the
//! standalone macros cannot see. A `for` loop whose body starts with `invariant!` or
//! `partial_invariant!` calls naming `iter` is desugared first, so that `iter`, and `iter_old` and
//! `produced` when named, exist (see
//! [`mod@crate::for_loop`]), and the references to a labelled loop's ghosts are resolved
//! (see [`mod@crate::loop_label`]).
//! That also extends the function's where clause with the `Model` predicates for every
//! in-scope type parameter (and for `Self` when used), since each injected marker call
//! instantiates a `Model`-bounded formula function with the host's own generics; a method of a
//! trait impl, which cannot add a bound its trait lacks, gets none.
//!
//! A `thrust_macros::block_contract!(...)` in the body is expanded in place with the function it is
//! copied into nested at it, which re-declares the host's generics, where clause and `Self` (see
//! [`mod@crate::block_contract`]).
//!
//! On an `impl`/`trait`, each method is stamped with the enclosing header — which is what
//! method-level `requires`/`ensures` read to recover the outer generics — and with this
//! attribute, so a method's body is threaded by an expansion of its own.
//!
//! On an `impl Trait for Ty`, the method-level `requires`/`ensures` are additionally
//! moved out to sibling free functions as extern-spec wrappers (see [`extern_spec_impl`]),
//! since their expansion cannot live in a trait impl.

use proc_macro::TokenStream;
use proc_macro2::TokenStream as TokenStream2;
use quote::{format_ident, quote};
use syn::{
    parse::{Parse, ParseStream},
    visit_mut::VisitMut,
    Signature,
};

use crate::formula_fn_lifting::EnclosingContext;
use crate::scope_binders::Scope;
use crate::{fn_outer_item::FnOuterItem, spec::FnItemWithSignature};

pub fn expand(item: TokenStream) -> TokenStream {
    match syn::parse_macro_input!(item as ContextItem) {
        ContextItem::Fn(func) => expand_fn(func),
        ContextItem::Outer(outer_item) => expand_outer(outer_item),
    }
}

/// An item `#[thrust_macros::context]` applies to.
enum ContextItem {
    Fn(FnItemWithSignature),
    Outer(FnOuterItem),
}

impl Parse for ContextItem {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        use syn::parse::discouraged::Speculative as _;

        let fork = input.fork();
        if let Ok(func) = fork.parse::<FnItemWithSignature>() {
            input.advance_to(&fork);
            return Ok(Self::Fn(func));
        }

        input.parse().map(Self::Outer)
    }
}

/// Hands each method the enclosing header, and the attribute that puts it to use.
/// For a trait impl, also emits the sibling impl carrying the methods' specifications.
fn expand_outer(mut outer_item: FnOuterItem) -> TokenStream {
    let extern_specs = match &mut outer_item {
        FnOuterItem::ItemImpl(item_impl) if item_impl.trait_.is_some() => {
            match extern_spec_impl(item_impl) {
                Ok(tokens) => tokens,
                Err(e) => return e.to_compile_error().into(),
            }
        }
        _ => TokenStream2::new(),
    };

    let header = outer_item.clone().into_header_only();
    let method_attrs: [syn::Attribute; 2] = [
        syn::parse_quote!(#[thrust::_outer_context(#header)]),
        syn::parse_quote!(#[::thrust_macros::context]),
    ];
    match &mut outer_item {
        FnOuterItem::ItemImpl(item_impl) => {
            for item in &mut item_impl.items {
                let syn::ImplItem::Fn(item) = item else {
                    continue;
                };
                item.attrs.extend(method_attrs.clone());
            }
        }
        FnOuterItem::ItemTrait(item_trait) => {
            for item in &mut item_trait.items {
                let syn::TraitItem::Fn(item) = item else {
                    continue;
                };
                item.attrs.extend(method_attrs.clone());
            }
        }
    }
    quote! {
        #outer_item
        #extern_specs
    }
    .into()
}

/// Moves the `requires`/`ensures` of each specified method of `impl Trait for Ty` out to free
/// functions next to the impl, and returns them (nothing when no method is specified).
///
/// The expansion of a specification is not a single item: it needs the two
/// `#[thrust::formula_fn]` companions and the `#[thrust::extern_spec_fn]` wrapper that
/// links them to the specified function. Emitted in place, none of the three is a member
/// of the trait (E0407), so instead the wrapper is emitted next to the impl, as a free
/// function over the impl's generics with `Self` read as the self type (an inherent impl
/// would not do: rustc takes none for a reference, a foreign type or a bare type parameter).
/// The wrapper's body is a tail call to the
/// specified method, which is how `#[thrust::extern_spec_fn]` names its target; only the
/// wrapper is skipped from the analysis, so the trait impl's own body is still verified
/// against the specification, and static call sites of the method use it.
fn extern_spec_impl(item_impl: &mut syn::ItemImpl) -> syn::Result<TokenStream2> {
    let Some((trait_path, _)) = &item_impl.trait_ else {
        return Ok(TokenStream2::new());
    };
    let written_trait_path = trait_path.clone();
    let mut self_ty = (*item_impl.self_ty).clone();
    // `Self::Assoc` has no meaning in a free function, so the wrapper signatures spell out what
    // this impl declares the projection to be.
    let assoc_types: Vec<(syn::Ident, syn::Type)> = item_impl
        .items
        .iter()
        .filter_map(|item| match item {
            syn::ImplItem::Type(ty) if ty.generics.params.is_empty() => {
                Some((ty.ident.clone(), ty.ty.clone()))
            }
            _ => None,
        })
        .collect();

    let named_self_ty = name_elided_lifetimes(&self_ty);
    let free_generics = free_function_generics(&item_impl.generics, named_self_ty.is_some());
    if let Some(named) = named_self_ty {
        self_ty = named;
    }
    // The trait path may name `Self` (`impl Add<Self> for Foo`), which is unbound in a free
    // function: it is read as the self type like the rest of the signature.
    let mut trait_path = written_trait_path.clone();
    ParamAsSelf {
        host: &BlanketHost {
            generics: &free_generics,
            self_ty: &self_ty,
            trait_path: &written_trait_path,
            assoc_types: &assoc_types,
        },
    }
    .visit_path_mut(&mut trait_path);
    let mut wrappers = Vec::new();
    for item in &mut item_impl.items {
        let syn::ImplItem::Fn(method) = item else {
            continue;
        };
        let specs = take_spec_attrs(&mut method.attrs);
        if specs.is_empty() {
            continue;
        }
        if is_destructor(&trait_path, method) {
            return Err(syn::Error::new_spanned(
                &specs[0],
                "a `Drop::drop` takes no `requires` or `ensures`: Rust runs it wherever a value \
                 is dropped, so Thrust checks it under `requires(true)` and infers its effect",
            ));
        }
        wrappers.push(blanket_extern_spec_fn(
            method,
            &specs,
            &BlanketHost {
                generics: &free_generics,
                self_ty: &self_ty,
                trait_path: &trait_path,
                assoc_types: &assoc_types,
            },
        )?);
    }
    if wrappers.is_empty() {
        return Ok(TokenStream2::new());
    }
    Ok(quote!(#(#wrappers)*))
}

/// The impl's generics for the free functions, with the lifetime `'_thrust_impl` declared when
/// the self type has elided lifetimes (see [`name_elided_lifetimes`]).
fn free_function_generics(generics: &syn::Generics, names_impl_lifetime: bool) -> syn::Generics {
    let mut generics = generics.clone();
    if names_impl_lifetime {
        generics.params.insert(
            0,
            syn::GenericParam::Lifetime(syn::LifetimeParam::new(impl_lifetime())),
        );
    }
    generics
}

fn impl_lifetime() -> syn::Lifetime {
    syn::Lifetime::new("'_thrust_impl", proc_macro2::Span::mixed_site())
}

/// The self type `ty` with its elided lifetimes (`impl Tr for &T`) named `'_thrust_impl`, so
/// that every place the free function writes the self type means the same one; `None` when it
/// has none.
fn name_elided_lifetimes(ty: &syn::Type) -> Option<syn::Type> {
    let mut named = ty.clone();
    ElidedToSelfLifetime {
        lifetime: &impl_lifetime(),
    }
    .visit_type_mut(&mut named);
    (named != *ty).then_some(named)
}

/// What an impl gives the free functions that stand for its methods.
struct BlanketHost<'a> {
    generics: &'a syn::Generics,
    /// The impl's self type, which `Self` stands for in the free functions.
    self_ty: &'a syn::Type,
    trait_path: &'a syn::Path,
    assoc_types: &'a [(syn::Ident, syn::Type)],
}

/// The extern-spec wrapper of one specified method of a trait impl, as a free function: the
/// impl's generics followed by the method's, the receiver as a parameter named `self_` (which is
/// what the specification macros lower `self` to), and `Self` read as the impl's self type.
/// A free function is what the specification macros take for any function, whatever the self
/// type, and it tail-calls the method. The name carries the self type and the whole trait path
/// (see [`blanket_wrapper_name`]), so impls of different traits, of one trait at different
/// arguments or for different self types, that share a method name do not clash.
fn blanket_extern_spec_fn(
    method: &syn::ImplItemFn,
    specs: &[syn::Attribute],
    host: &BlanketHost,
) -> syn::Result<TokenStream2> {
    let name = &method.sig.ident;
    let turbofish = crate::spec::generic_turbofish(&method.sig.generics);

    let mut sig = method.sig.clone();
    sig.ident = blanket_wrapper_name(host.self_ty, host.trait_path, name);
    sig.generics = merged_generics(host.generics, &sig.generics);
    let (args, receiver_lifetime) = receiver_as_parameter(&mut sig)?;
    if let Some(lifetime) = &receiver_lifetime {
        give_result_the_receiver_lifetime(&mut sig, lifetime);
    }
    ParamAsSelf { host }.visit_signature_mut(&mut sig);
    let specs = read_specs_at_self_ty(specs, host.self_ty);

    let self_ty = host.self_ty;
    let trait_path = host.trait_path;
    Ok(quote! {
        #[thrust::extern_spec_fn]
        #[allow(dead_code, non_snake_case)]
        #(#specs)*
        #sig {
            <#self_ty as #trait_path>::#name #turbofish(#(#args),*)
        }
    })
}

/// The name of an impl's wrapper: the trait's last segment and a hash of the self type and the
/// whole trait path tokens, which tell `a::Tr` from `b::Tr`, `Tr<i32>` from `Tr<u32>` and `u8`
/// from `u16`, then the method's name.
fn blanket_wrapper_name(
    self_ty: &syn::Type,
    trait_path: &syn::Path,
    method: &syn::Ident,
) -> syn::Ident {
    use quote::ToTokens as _;
    // FNV-1a: stable across runs, unlike the standard hasher
    let hash = format!(
        "{} as {}",
        self_ty.to_token_stream(),
        trait_path.to_token_stream()
    )
    .bytes()
    .fold(0xcbf29ce484222325u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3)
    });
    let trait_name = &trait_path
        .segments
        .last()
        .expect("a trait path has a segment")
        .ident;
    format_ident!(
        "_thrust_extern_spec_{}_{:08x}_{}",
        trait_name,
        hash as u32,
        method
    )
}

/// Turns the receiver of `sig` into a parameter `self_` and names each parameter by an
/// argument, which are returned. The lifetime of a reference receiver is also returned, named
/// when it was elided, since elision gives it to the result.
fn receiver_as_parameter(
    sig: &mut syn::Signature,
) -> syn::Result<(Vec<TokenStream2>, Option<syn::Lifetime>)> {
    let mut args = Vec::new();
    let mut lifetime = None;
    for arg in &mut sig.inputs {
        match arg {
            syn::FnArg::Receiver(receiver) => {
                let self_ = format_ident!("self_");
                let mutability = receiver.mutability;
                let mut ty = crate::receiver_type(receiver);
                if let syn::Type::Reference(reference) = &mut ty {
                    let named = reference.lifetime.get_or_insert_with(|| {
                        syn::Lifetime::new("'_thrust_self", proc_macro2::Span::mixed_site())
                    });
                    lifetime = Some(named.clone());
                }
                *arg = syn::parse_quote!(#mutability #self_: #ty);
                args.push(quote!(#self_));
            }
            syn::FnArg::Typed(pat_type) => {
                let syn::Pat::Ident(pat_ident) = &*pat_type.pat else {
                    return Err(syn::Error::new_spanned(
                        &pat_type.pat,
                        "a specified method of a trait impl takes each parameter by name",
                    ));
                };
                let ident = &pat_ident.ident;
                args.push(quote!(#ident));
            }
        }
    }
    Ok((args, lifetime))
}

/// Gives the elided lifetimes of the result the receiver's, as elision does in a method, and
/// declares that lifetime when the receiver left it elided.
fn give_result_the_receiver_lifetime(sig: &mut syn::Signature, lifetime: &syn::Lifetime) {
    ElidedToSelfLifetime { lifetime }.visit_return_type_mut(&mut sig.output);
    if sig
        .generics
        .lifetimes()
        .any(|def| def.lifetime == *lifetime)
    {
        return;
    }
    sig.generics.params.insert(
        0,
        syn::GenericParam::Lifetime(syn::LifetimeParam::new(lifetime.clone())),
    );
}

/// The specification attributes with `self` and `Self` in their tokens read at `self_` and
/// `self_ty`.
fn read_specs_at_self_ty(specs: &[syn::Attribute], self_ty: &syn::Type) -> Vec<syn::Attribute> {
    specs
        .iter()
        .map(|spec| {
            let mut spec = spec.clone();
            if let syn::Meta::List(list) = &mut spec.meta {
                list.tokens = reread_self_in_tokens(list.tokens.clone(), self_ty);
            }
            spec
        })
        .collect()
}

/// The impl's generics followed by the method's, lifetimes first as rustc requires.
fn merged_generics(
    impl_generics: &syn::Generics,
    method_generics: &syn::Generics,
) -> syn::Generics {
    let mut merged = impl_generics.clone();
    merged.params.extend(method_generics.params.iter().cloned());
    let (lifetimes, others): (Vec<_>, Vec<_>) = merged
        .params
        .into_iter()
        .partition(|param| matches!(param, syn::GenericParam::Lifetime(_)));
    merged.params = lifetimes.into_iter().chain(others).collect();
    if let Some(method_where) = &method_generics.where_clause {
        merged
            .make_where_clause()
            .predicates
            .extend(method_where.predicates.iter().cloned());
    }
    merged
}

/// Reads `self` as the parameter `self_` and `Self` as `self_ty` in a specification's tokens.
/// A `Self::` that is not a bare parameter reads as `<self_ty>::`, which is how a path
/// continues from a type that is not a path.
fn reread_self_in_tokens(tokens: TokenStream2, self_ty: &syn::Type) -> TokenStream2 {
    use proc_macro2::TokenTree;
    use quote::ToTokens as _;
    let is_param_like = matches!(self_ty, syn::Type::Path(path) if path.qself.is_none() && path.path.get_ident().is_some());
    let mut out = Vec::new();
    let mut tokens = tokens.into_iter().peekable();
    while let Some(token) = tokens.next() {
        match token {
            TokenTree::Ident(ident) if ident == "self" => {
                out.push(TokenTree::Ident(syn::Ident::new("self_", ident.span())))
            }
            TokenTree::Ident(ident) if ident == "Self" => {
                let continues = matches!(
                    tokens.peek(),
                    Some(TokenTree::Punct(punct)) if punct.as_char() == ':'
                );
                if continues && !is_param_like {
                    out.extend(quote!(<#self_ty>));
                } else {
                    out.extend(self_ty.to_token_stream());
                }
            }
            TokenTree::Group(group) => {
                let mut rewritten = proc_macro2::Group::new(
                    group.delimiter(),
                    reread_self_in_tokens(group.stream(), self_ty),
                );
                rewritten.set_span(group.span());
                out.push(TokenTree::Group(rewritten));
            }
            token => out.push(token),
        }
    }
    out.into_iter().collect()
}

/// Gives the elided lifetimes of a type a given lifetime: those of a return type the lifetime
/// of the receiver, as elision does in a method, and those of an impl's self type one of the
/// impl's. A function pointer, a `Fn(..)` sugar and a `for<'a>` bound each have a binder of
/// their own, which owns the lifetimes elided inside it, so they are left as they are.
struct ElidedToSelfLifetime<'a> {
    lifetime: &'a syn::Lifetime,
}

impl VisitMut for ElidedToSelfLifetime<'_> {
    fn visit_type_reference_mut(&mut self, reference: &mut syn::TypeReference) {
        syn::visit_mut::visit_type_reference_mut(self, reference);
        reference
            .lifetime
            .get_or_insert_with(|| self.lifetime.clone());
    }

    fn visit_lifetime_mut(&mut self, lifetime: &mut syn::Lifetime) {
        if lifetime.ident == "_" {
            *lifetime = self.lifetime.clone();
        }
    }

    fn visit_type_fn_ptr_mut(&mut self, _: &mut syn::TypeFnPtr) {}

    fn visit_parenthesized_generic_arguments_mut(
        &mut self,
        _: &mut syn::ParenthesizedGenericArguments,
    ) {
    }

    fn visit_trait_bound_mut(&mut self, bound: &mut syn::TraitBound) {
        if bound.lifetimes.is_none() {
            syn::visit_mut::visit_trait_bound_mut(self, bound);
        }
    }
}

/// Rewrites `Self` as the impl's self type: `Self` itself; `Self::Assoc` as the impl's own
/// definition of `Assoc` when it has one, else as the trait's projection on the self type.
struct ParamAsSelf<'a> {
    host: &'a BlanketHost<'a>,
}

impl VisitMut for ParamAsSelf<'_> {
    fn visit_type_mut(&mut self, ty: &mut syn::Type) {
        if let Some(read) = self.read_self_path(ty) {
            *ty = read;
        }
        syn::visit_mut::visit_type_mut(self, ty);
    }
}

impl ParamAsSelf<'_> {
    /// What the path type `ty` is when it starts with `Self`.
    fn read_self_path(&self, ty: &syn::Type) -> Option<syn::Type> {
        let syn::Type::Path(type_path) = ty else {
            return None;
        };
        if type_path.qself.is_some() {
            return None;
        }
        let mut segments = type_path.path.segments.iter();
        if segments.next()?.ident != "Self" {
            return None;
        }
        let param = self.host.self_ty;
        let rest: Vec<_> = segments.collect();
        let Some(first) = rest.first() else {
            return Some(syn::parse_quote!(#param));
        };
        let defined = self
            .host
            .assoc_types
            .iter()
            .find(|(name, _)| *name == first.ident);
        if let (Some((_, definition)), 1) = (defined, rest.len()) {
            return Some(definition.clone());
        }
        let trait_path = self.host.trait_path;
        Some(syn::parse_quote!(<#param as #trait_path>::#(#rest)::*))
    }
}

/// Whether `method` is `drop` of an impl of `Drop`, which a specification wrapper cannot call
/// (E0040).
fn is_destructor(trait_path: &syn::Path, method: &syn::ImplItemFn) -> bool {
    trait_path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == "Drop")
        && method.sig.ident == "drop"
}

/// Takes the specification attributes off a method, keeping their order.
fn take_spec_attrs(attrs: &mut Vec<syn::Attribute>) -> Vec<syn::Attribute> {
    let (specs, rest) = std::mem::take(attrs).into_iter().partition(is_spec_attr);
    *attrs = rest;
    specs
}

fn is_spec_attr(attr: &syn::Attribute) -> bool {
    crate::clause_attr_names::CLAUSE_ATTRS
        .iter()
        .any(|name| crate::block_contract::is_thrust_macro_path(attr.path(), name))
}

/// Rewrites each spec macro in the body into its context-carrying counterpart and, outside a
/// trait impl, extends the where clause with the `Model` predicates those calls need. A body
/// naming no spec macro — or a trait method that has no body at all — is left as it is.
///
/// The where clause also gets `<T as Model>::Ty: PartialEq` of each such `T`, which formulas no
/// longer need (their `==` is `log_eq_args`): functions of `tests/rustc_coroutine` rely on it to
/// call iterators whose impls still state that bound. A method of a trait impl cannot add a bound
/// its trait lacks (rustc's E0276), so there a bound is either implied by the impl's own
/// predicates already or an error: it gets none, and a formula that needs a `Model` bound the
/// impl does not state fails at the formula, with rustc's E0277.
fn expand_fn(mut func: FnItemWithSignature) -> TokenStream {
    let outer = match crate::extract_outer_context(func.attrs()) {
        Ok(outer) => outer,
        Err(e) => return e.to_compile_error().into(),
    };

    let host_sig = func.sig().clone();
    let inherited_attrs = crate::block_contract::inherited_attrs(func.attrs());
    let mut injector = ContextInjector {
        sig: &host_sig,
        outer: outer.as_ref(),
        injected: false,
        inherited_attrs: &inherited_attrs,
        scope: Scope::of_fn(&host_sig),
    };
    if let Some(body) = func.block_mut() {
        injector.visit_block_mut(body);
    }
    if !injector.injected {
        return quote!(#func).into();
    }

    let type_lowering = match &outer {
        Some(outer) => crate::FormulaFnTypeLowering::with_outer_context(&host_sig, outer),
        None => crate::FormulaFnTypeLowering::new(&host_sig),
    };
    // In a trait these include `Self`'s, a type parameter there. In an impl `Self` is the impl's
    // type, whose `Model` the impl's own predicates give: a `Self: Model` here would shadow the
    // `Model` impl, so that `<Self as Model>::Ty` no longer normalizes in the function and its
    // formulas read `Self` at a sort of its own.
    let in_trait_impl =
        matches!(&outer, Some(FnOuterItem::ItemImpl(item_impl)) if item_impl.trait_.is_some());
    let mut predicates = Vec::new();
    if !in_trait_impl {
        predicates = type_lowering.model_where_predicates();
        let model_eq = crate::formula_fn_type_lowering::model_partial_eq_predicates(&predicates);
        predicates.extend(model_eq);
    }
    if !predicates.is_empty() {
        func.sig_mut()
            .generics
            .make_where_clause()
            .predicates
            .extend(predicates);
    }

    quote!(#func).into()
}

/// Gives the context of `sig` (and `outer`) to the spec macros written in `expr`, as
/// `#[thrust_macros::context]` does for the function body: a `closure!` expanded with the
/// context runs this over its own body, so a `closure!`, `ghost!` or loop invariant nested in
/// it is rewritten too, at any depth.
pub(crate) fn inject_into_expr(sig: &Signature, outer: Option<&FnOuterItem>, expr: &mut syn::Expr) {
    let mut injector = ContextInjector {
        sig,
        outer,
        injected: false,
        inherited_attrs: &[],
        scope: Scope::default(),
    };
    injector.visit_expr_mut(expr);
}

struct ContextInjector<'a> {
    sig: &'a Signature,
    outer: Option<&'a FnOuterItem>,
    injected: bool,
    /// The host's attributes that the functions its `block_contract!` blocks are copied into
    /// carry too.
    inherited_attrs: &'a [syn::Attribute],
    /// The declarations in scope where the walk is, which give the binders a formula leaves out.
    scope: Scope,
}

impl ContextInjector<'_> {
    fn inject_context(&self, closure: &TokenStream2) -> TokenStream2 {
        let sig = self.sig;
        let outer_attr = self
            .outer
            .map(|outer| quote!(#[thrust::_outer_context(#outer)]));

        quote! {
            #outer_attr
            #sig;
            #closure
        }
    }
}

impl ContextInjector<'_> {
    /// What replaces `mac`, a `block_contract!` with the attributes `attrs` written on it, or
    /// `None` for any other macro: the block in place with its copy nested at it, which
    /// re-declares the host's generics and `Self` (an attribute is seen only here, as a macro does
    /// not see those on its call). The host's spec macros in the block get the context as the
    /// host's other code does; the copy has its own.
    fn expand_block_contract(
        &mut self,
        attrs: &[syn::Attribute],
        mac: &syn::Macro,
    ) -> Option<TokenStream2> {
        if !crate::block_contract::is_block_contract(&mac.path) {
            return None;
        }
        if !crate::block_contract::is_thrust_block_contract(&mac.path) {
            // another path: rustc decides which macro it is, as in the macro form (the call has
            // the `@in_place` token where it is nested); with attributes, only Thrust's reads them
            if attrs.is_empty() {
                return None;
            }
            return Some(
                crate::block_contract::foreign_path_attrs_error(&mac.path).to_compile_error(),
            );
        }
        let contract = match crate::block_contract::BlockContract::parse_attributed(attrs, mac) {
            Ok(contract) => contract,
            Err(_) if attrs.is_empty() => return None,
            Err(e) => return Some(e.to_compile_error()),
        };
        let context = EnclosingContext::new(self.sig.clone(), self.outer.cloned());
        // the host's where clause gets the `Model` predicates, as for a spec macro
        self.injected = true;
        Some(contract.expand_in_place(Some(&context), self.inherited_attrs))
    }
}

impl VisitMut for ContextInjector<'_> {
    /// The function a `block_contract!` block is copied into has its own context.
    fn visit_item_fn_mut(&mut self, item: &mut syn::ItemFn) {
        if item.attrs.iter().any(is_extracted_block_attr) {
            return;
        }
        syn::visit_mut::visit_item_fn_mut(self, item);
    }

    fn visit_block_mut(&mut self, block: &mut syn::Block) {
        self.scope.enter();
        syn::visit_mut::visit_block_mut(self, block);
        self.scope.leave();
    }

    fn visit_local_mut(&mut self, local: &mut syn::Local) {
        let declared = local.clone();
        syn::visit_mut::visit_local_mut(self, local);
        self.scope.declare_local(&declared);
    }

    fn visit_expr_closure_mut(&mut self, closure: &mut syn::ExprClosure) {
        self.scope.enter();
        for input in &closure.inputs {
            self.scope.declare_pat(input, None);
        }
        self.visit_expr_mut(&mut closure.body);
        self.scope.leave();
    }

    fn visit_arm_mut(&mut self, arm: &mut syn::Arm) {
        self.scope.enter();
        self.scope.declare_pat(&arm.pat, None);
        syn::visit_mut::visit_arm_mut(self, arm);
        self.scope.leave();
    }

    /// The names an `if let` or `while let` binds are in scope in its body only.
    fn visit_expr_if_mut(&mut self, expr_if: &mut syn::ExprIf) {
        self.scope.enter();
        self.visit_expr_mut(&mut expr_if.cond);
        self.visit_block_mut(&mut expr_if.then_branch);
        self.scope.leave();
        if let Some((_, else_branch)) = &mut expr_if.else_branch {
            self.visit_expr_mut(else_branch);
        }
    }

    fn visit_expr_while_mut(&mut self, expr_while: &mut syn::ExprWhile) {
        self.scope.enter();
        self.visit_expr_mut(&mut expr_while.cond);
        self.visit_block_mut(&mut expr_while.body);
        self.scope.leave();
    }

    fn visit_expr_let_mut(&mut self, expr_let: &mut syn::ExprLet) {
        self.visit_expr_mut(&mut expr_let.expr);
        self.scope.declare_pat(&expr_let.pat, None);
    }

    fn visit_expr_for_loop_mut(&mut self, for_loop: &mut syn::ExprForLoop) {
        self.visit_expr_mut(&mut for_loop.expr);
        self.scope.enter();
        self.scope.declare_pat(&for_loop.pat, None);
        self.visit_block_mut(&mut for_loop.body);
        self.scope.leave();
    }

    /// An item declared in the body sees none of the body's variables; a function sees its own
    /// parameters.
    fn visit_item_mut(&mut self, item: &mut syn::Item) {
        let own = match item {
            syn::Item::Fn(item_fn) => Scope::of_fn(&item_fn.sig),
            _ => Scope::default(),
        };
        let outer = std::mem::replace(&mut self.scope, own);
        syn::visit_mut::visit_item_mut(self, item);
        self.scope = outer;
    }

    fn visit_stmt_mut(&mut self, stmt: &mut syn::Stmt) {
        if let syn::Stmt::Macro(stmt_macro) = stmt {
            if let Some(block) = self.expand_block_contract(&stmt_macro.attrs, &stmt_macro.mac) {
                let block: syn::Expr = syn::parse_quote!(#block);
                *stmt = syn::Stmt::Expr(block, stmt_macro.semi_token);
                syn::visit_mut::visit_stmt_mut(self, stmt);
                return;
            }
        }
        syn::visit_mut::visit_stmt_mut(self, stmt);
    }

    fn visit_expr_mut(&mut self, expr: &mut syn::Expr) {
        if let syn::Expr::Macro(expr_macro) = expr {
            if let Some(block) = self.expand_block_contract(&expr_macro.attrs, &expr_macro.mac) {
                *expr = syn::parse_quote!(#block);
                syn::visit_mut::visit_expr_mut(self, expr);
                return;
            }
        }
        if let syn::Expr::Closure(closure) = expr {
            if crate::closure::has_clause_attribute(closure) {
                // It expands as its `closure!` does under the context, which also gives the
                // context to its body.
                let context = EnclosingContext::new(self.sig.clone(), self.outer.cloned());
                self.injected = true;
                *expr = match crate::closure::expand_attributed(closure.clone(), Some(&context)) {
                    Ok(expansion) => syn::Expr::Closure(expansion),
                    Err(e) => {
                        syn::parse2(e.to_compile_error()).expect("a compile error is an expression")
                    }
                };
                return;
            }
        }
        crate::loop_label::reject_in_labelled(expr);
        if let syn::Expr::ForLoop(for_loop) = expr {
            if let Some(desugared) = crate::for_loop::desugar(for_loop) {
                *expr = desugared;
            }
        }
        syn::visit_mut::visit_expr_mut(self, expr);
    }

    fn visit_macro_mut(&mut self, mac: &mut syn::Macro) {
        if let Some(span) = crate::block_attr_scan::lost_block_attribute(mac.tokens.clone()) {
            crate::loop_label::replace_with_error(mac, span, LOST_BLOCK_ATTRIBUTE);
            return;
        }
        if is_use_lemma(&mac.path) {
            // Only a use with a formula macro among its arguments needs the context; any other is
            // left as written.
            if mentions_formula_macro(mac.tokens.clone()) {
                self.injected = true;
                mac.tokens = self.inject_context(&mac.tokens);
                mac.path = syn::parse_quote!(::thrust_macros::_use_lemma_with_context);
            }
            return;
        }
        let Some(with_context) = context_carrying_form(&mac.path) else {
            return;
        };
        if let Some(reference) = unresolved_reference(mac) {
            let message = crate::loop_label::unresolved_message(&reference);
            crate::loop_label::replace_with_error(mac, reference.span, &message);
            return;
        }
        if let Some(entry_values) = fills_binders(&mac.path) {
            match self.scope.fill_binders(mac.tokens.clone(), entry_values) {
                Ok(tokens) => mac.tokens = tokens,
                Err(e) => {
                    let message = e.to_string();
                    crate::loop_label::replace_with_error(mac, e.span(), &message);
                    return;
                }
            }
        }
        self.injected = true;
        mac.tokens = self.inject_context(&mac.tokens);
        mac.path = with_context;
    }
}

/// The error for `#[thrust::trusted]` or `#[thrust::callable]` on a `block_contract!` call in the
/// arguments of another macro ([`crate::block_attr_scan::lost_block_attribute`]).
const LOST_BLOCK_ATTRIBUTE: &str = "this attribute is not read: a `block_contract!` call in the \
    arguments of another macro is not seen by Thrust, so the block would be verified as written; \
    write the call outside the macro's arguments (bind the block to a variable or a statement of \
    its own), or add a `#[thrust_macros::requires(..)]` or `#[thrust_macros::ensures(..)]` \
    attribute, which rustc expands on the call";

/// `#[thrust::extracted_block]`, which marks the function a `block_contract!` block is copied into.
fn is_extracted_block_attr(attr: &syn::Attribute) -> bool {
    let expected: syn::Path = syn::parse_quote!(thrust::extracted_block);
    attr.path() == &expected
}

/// For a formula macro whose binders [`Scope::fill_binders`] fills, whether it reads parameters'
/// entry values (`old!(x)`); `None` for any other macro.
fn fills_binders(path: &syn::Path) -> Option<bool> {
    let name = path.segments.last()?.ident.to_string();
    match crate::invariant::Marker::of_macro(&name)
        .or_else(|| crate::invariant::Marker::statement_of_macro(&name))
    {
        Some(marker) => Some(marker.reads_entry_values()),
        None => matches!(name.as_str(), "ghost" | "choose").then_some(false),
    }
}

fn is_use_lemma(path: &syn::Path) -> bool {
    path.segments
        .last()
        .is_some_and(|segment| segment.ident == "use_lemma")
}

/// Whether the arguments of a `use_lemma!` hold a macro that takes the context (a `ghost!` that
/// makes a value of the lemma's, say), by the list [`context_carrying_form`] gives, which the
/// driver's rule (`context_inject.rs`) uses the names of too.
fn mentions_formula_macro(tokens: TokenStream2) -> bool {
    struct Finder(bool);
    impl<'ast> syn::visit::Visit<'ast> for Finder {
        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            self.0 |= context_carrying_form(&mac.path).is_some();
        }
    }
    let Ok(call) = syn::parse2::<syn::Expr>(tokens) else {
        return false;
    };
    let mut finder = Finder(false);
    syn::visit::Visit::visit_expr(&mut finder, &call);
    finder.0
}

/// A reference to a labelled loop's ghost left in `mac`, a formula macro, once the loops around
/// it are desugared: no loop of this function or closure body has its label.
fn unresolved_reference(mac: &syn::Macro) -> Option<crate::loop_label::Reference> {
    if !crate::loop_label::is_formula_macro(&mac.path) {
        return None;
    }
    crate::loop_label::references(&mac.tokens)
        .into_iter()
        .next()
}

/// The context-carrying counterpart of a spec macro that takes a formula over live
/// variables, or `None` for any other macro.
fn context_carrying_form(path: &syn::Path) -> Option<syn::Path> {
    // TODO: identify the macro precisely
    let name = path.segments.last()?.ident.to_string();
    if !crate::formula_macro_names::FORMULA_MACROS.contains(&name.as_str()) {
        return None;
    }
    let marker = crate::invariant::Marker::of_macro(&name)
        .or_else(|| crate::invariant::Marker::statement_of_macro(&name));
    if let Some(marker) = marker {
        return Some(marker.with_context_path());
    }
    match name.as_str() {
        "ghost" => Some(syn::parse_quote!(::thrust_macros::_ghost_with_context)),
        "choose" => Some(syn::parse_quote!(::thrust_macros::_choose_with_context)),
        "closure" => Some(syn::parse_quote!(::thrust_macros::_closure_with_context)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{context_carrying_form, is_spec_attr};
    use crate::formula_macro_names::FORMULA_MACROS;

    fn attr(text: &str) -> syn::Attribute {
        let file: syn::File = syn::parse_str(&format!("{text} fn f() {{}}")).unwrap();
        let syn::Item::Fn(item) = &file.items[0] else {
            unreachable!()
        };
        item.attrs[0].clone()
    }

    /// The driver's loader (`src/context_inject.rs`) decides by `FORMULA_MACROS` whether a function
    /// needs `context`, so it must name exactly the macros `context` rewrites.
    #[test]
    fn formula_macro_names_are_the_ones_context_rewrites() {
        for name in FORMULA_MACROS {
            let path: syn::Path = syn::parse_str(name).unwrap();
            assert!(context_carrying_form(&path).is_some(), "{name}");
        }
        for name in ["use_lemma", "block_contract", "requires"] {
            let path: syn::Path = syn::parse_str(name).unwrap();
            assert!(context_carrying_form(&path).is_none(), "{name}");
        }
    }

    #[test]
    fn spec_attrs_are_thrust_macros_as_written() {
        for text in [
            "#[requires(true)]",
            "#[ensures(true)]",
            "#[thrust_macros::requires(true)]",
            "#[::thrust_macros::ensures(true)]",
            "#[thrust_macros::_requires_ensures(true)]",
        ] {
            assert!(is_spec_attr(&attr(text)), "{text}");
        }
    }

    #[test]
    fn another_path_is_left_to_rustc() {
        for text in [
            "#[other::requires(true)]",
            "#[::requires(true)]",
            "#[a::thrust_macros::requires(true)]",
            "#[inline]",
        ] {
            assert!(!is_spec_attr(&attr(text)), "{text}");
        }
    }
}
