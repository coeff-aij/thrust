//! Expansion of `thrust_macros::block_contract!`, a contract on a block written as the function
//! the block would be extracted into, with the body executed in place:
//!
//! ```ignore
//! #[ATTR]*
//! block_contract!(
//!     |a1: T1, mut a2: T2, a3: &mut T3| -> R
//!     requires(REQUIRES),
//!     ensures(ENSURES),
//!     { BODY }
//! )
//! ```
//!
//! The attributes written on the call (`#[thrust::trusted] block_contract!(..)`, as an expression
//! or a statement) are the function's: each is put on it as written, so that a block is
//! `#[thrust::trusted]` or `#[thrust::callable]` as a function is. A
//! `#[thrust_macros::requires(..)]` or `#[thrust_macros::ensures(..)]` among them is the clause
//! `requires(..)` or `ensures(..)`, read with the names `ensures` has here, before the clauses
//! written in the call. A bang macro does not see the attributes on its call, so they reach the
//! expansion another way, in one step either way: `#[thrust_macros::context]`, which the driver
//! puts on a function with such a call, reads the call with its attributes
//! ([`BlockContract::parse_attributed`]), and without it a `requires` or `ensures` attribute
//! expands the call it is written on ([`expand_attribute`]).
//!
//! The block expands to
//! `{ fn COPY(..) { BODY } let b = __block_contract_branch(); if b { COPY(args) } else { BODY } }`:
//! the marker `thrust_models::__block_contract_branch()` returns `false` when the program runs, so
//! the body runs in place, as written, and Thrust reads a call of the marker that this crate's
//! expansion wrote as the `if b` branch, by a rule of its own (the marker has no contract; Thrust's
//! `analyze::block_contract`), so it reads the call of the copy. The in-place branch ends with
//! `let _ = b;`, which tells Thrust where the block ends; `b` is mixed-site, so the body cannot
//! name it. The copy is a function nested at the block with exactly the block's signature and
//! contract, generated from the same text; it is verified as a function of its own. Nested at the
//! block, a name in it means what it means in place (the host's local items and `use`s included),
//! and a use of a host variable that is not a parameter is rustc's E0434. The host's generics,
//! where clause and `Self` are re-declared on it as on a lifted formula fn
//! ([`crate::formula_fn_lifting::Redeclared`]). Its parameters take the outer variables with
//! exactly their own types, checked at the block. A parameter written `mut` may be changed by the
//! body, and the copy returns its final value after the result, which the call assigns back (a
//! `&mut` parameter is the exception: it is reborrowed for the call, written through only when
//! written `mut`, and a `&mut` parameter not written `mut` gets `!p == *p` in `ensures`, which the
//! check of the body proves), so that `ensures` names the final value as `x`, the entry value as
//! `old!(x)` and the result as `result`. A `return` or `?` that leaves the block, and a new
//! reference given to a `&mut` parameter, are errors that the analysis reports.

use std::sync::atomic::{AtomicUsize, Ordering};

use proc_macro2::TokenStream;
use quote::ToTokens;
use quote::{format_ident, quote, quote_spanned};
use syn::parse::{Parse, ParseStream};
use syn::visit_mut::VisitMut;

use crate::fn_outer_item::FnOuterItem;
use crate::formula_fn_lifting::{
    finish_synthetic_self, redeclare_generics, redeclare_self, EnclosingContext,
};

mod kw {
    syn::custom_keyword!(requires);
    syn::custom_keyword!(ensures);
    syn::custom_keyword!(in_place);
}

/// The parsed form: the attributes, the parameters, the result type, the contract and the block.
pub struct BlockContract {
    /// The attributes of the extracted function other than `requires` and `ensures`, written on
    /// the call.
    attrs: Vec<syn::Attribute>,
    /// The type parameters the block declares, `<P: Bound>`, that its parameters' types and its
    /// contract name; they are generics of the extracted function.
    generics: syn::Generics,
    params: Vec<Param>,
    output: syn::ReturnType,
    requires: Vec<TokenStream>,
    ensures: Vec<TokenStream>,
    body: syn::Block,
    /// Written `@in_place` before the parameters: the call is nested in the body of another block
    /// that runs in place, and expands to the block in place without its copy
    /// ([`BlockContract::nested_in_place`]).
    in_place: bool,
    /// Where the code at the block points, which the errors about the region name: the call's
    /// path when the call was read with its attributes (under the context or attributed), whose
    /// expansion is not the call's own, or the call's site.
    span: proc_macro2::Span,
}

/// A parameter: `mut? name: ty`, which takes the outer variable of that name. `ty` is the
/// variable's type, written; a closure's type, which cannot be written, is a type parameter the
/// block declares with its `Fn` bound (`<F: Fn(i64) -> i64> |f: F|`).
struct Param {
    pat: syn::PatIdent,
    ty: syn::Type,
}

impl Param {
    /// Whether the type is written `&mut T`: such a parameter is passed as a call argument, its
    /// final value kept by the caller, and is not returned in-out. Parentheses and the invisible
    /// group of a `$t:ty` around the type are looked through, as rustc's lowering does, whose
    /// result Thrust's check of the copy reads (`check_mut_ref_parameters`).
    fn is_mut_ref(&self) -> bool {
        let mut ty = &self.ty;
        loop {
            match ty {
                syn::Type::Paren(paren) => ty = &paren.elem,
                syn::Type::Group(group) => ty = &group.elem,
                _ => break,
            }
        }
        matches!(ty, syn::Type::Reference(reference) if reference.mutability.is_some())
    }
}

impl Parse for Param {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let syn::Pat::Ident(pat) = syn::Pat::parse_single(input)? else {
            return Err(
                input.error("a parameter is a name: it takes the outer variable of that name")
            );
        };
        if pat.by_ref.is_some() || pat.subpat.is_some() {
            return Err(syn::Error::new_spanned(
                pat,
                "a parameter is a name: it takes the outer variable of that name",
            ));
        }
        if !input.peek(syn::Token![:]) {
            return Err(syn::Error::new_spanned(
                pat,
                "a parameter has its variable's type written; for a closure, whose type cannot be \
                 written, declare a type parameter with its `Fn` bound before the parameters \
                 (`<F: Fn(i64) -> i64> |f: F, ..|`)",
            ));
        }
        input.parse::<syn::Token![:]>()?;
        Ok(Param {
            pat,
            ty: input.parse()?,
        })
    }
}

/// Checks that each type parameter the block declares stands for a closure: one bound, `Fn`,
/// `FnMut` or `FnOnce`. A closure type has no method of its own, so a method called on the
/// parameter in the copy resolves as on the closure in place, through that bound (the analysis
/// checks the calls of trait methods on it, see `extracted_block_generics` in Thrust).
fn check_closure_generics(generics: &syn::Generics) -> syn::Result<()> {
    if let Some(where_clause) = &generics.where_clause {
        return Err(syn::Error::new_spanned(
            where_clause,
            "a type parameter of a block takes its one `Fn` bound in its declaration",
        ));
    }
    for param in &generics.params {
        let syn::GenericParam::Type(ty) = param else {
            return Err(syn::Error::new_spanned(
                param,
                "a block declares only type parameters, each for a closure",
            ));
        };
        let is_fn_bound = |bound: &syn::TypeParamBound| match bound {
            syn::TypeParamBound::Trait(trait_bound) => {
                trait_bound.path.segments.last().is_some_and(|segment| {
                    ["Fn", "FnMut", "FnOnce"].contains(&segment.ident.to_string().as_str())
                })
            }
            _ => false,
        };
        if ty.bounds.len() != 1 || !ty.bounds.iter().all(is_fn_bound) || ty.default.is_some() {
            return Err(syn::Error::new_spanned(
                ty,
                "a type parameter of a block stands for a closure: it has one bound, `Fn`, \
                 `FnMut` or `FnOnce`",
            ));
        }
    }
    Ok(())
}

fn clause<K: Parse>(input: ParseStream) -> syn::Result<TokenStream> {
    input.parse::<K>()?;
    let content;
    syn::parenthesized!(content in input);
    content.parse()
}

impl BlockContract {
    /// The form written as `tokens`.
    pub fn parse_tokens(tokens: TokenStream) -> syn::Result<Self> {
        syn::parse::Parser::parse2(|input: ParseStream| Self::parse_in(input), tokens)
    }

    /// The block written `#[ATTRS]* MAC`: the `requires` and `ensures` among `attrs` are clauses
    /// before those in `MAC`, the others the function's attributes.
    pub fn parse_attributed(attrs: &[syn::Attribute], mac: &syn::Macro) -> syn::Result<Self> {
        let mut contract = Self::parse_tokens(mac.tokens.clone())?;
        contract.span = syn::spanned::Spanned::span(&mac.path);
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        for attr in attrs {
            if attr.path().is_ident("cfg") || attr.path().is_ident("cfg_attr") {
                return Err(syn::Error::new_spanned(
                    attr,
                    "a `block_contract!` call cannot be configured out: the attributes on the call \
                     are those of the function the block is copied into; put the `#[cfg(..)]` on \
                     a block or a statement around the call",
                ));
            }
            match contract_clause(attr) {
                Some(Clause::Requires) => requires.push(attr.meta.require_list()?.tokens.clone()),
                Some(Clause::Ensures) => ensures.push(attr.meta.require_list()?.tokens.clone()),
                None => contract.attrs.push(attr.clone()),
            }
        }
        requires.append(&mut contract.requires);
        ensures.append(&mut contract.ensures);
        contract.requires = requires;
        contract.ensures = ensures;
        Ok(contract)
    }

    fn parse_in(input: ParseStream) -> syn::Result<Self> {
        let in_place = input.peek(syn::Token![@]);
        if in_place {
            input.parse::<syn::Token![@]>()?;
            input.parse::<kw::in_place>()?;
        }
        if input.peek(syn::Token![#]) {
            return Err(input.error(
                "the attributes of a block are written on the call: \
                 `#[thrust::trusted] block_contract!(..)`",
            ));
        }
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let generics = match input.peek(syn::Token![<]) {
            true => input.parse()?,
            false => syn::Generics::default(),
        };
        check_closure_generics(&generics)?;
        input.parse::<syn::Token![|]>()?;
        let mut params: Vec<Param> = Vec::new();
        while !input.peek(syn::Token![|]) {
            params.push(input.parse()?);
            if input.peek(syn::Token![,]) {
                input.parse::<syn::Token![,]>()?;
            }
        }
        input.parse::<syn::Token![|]>()?;
        let output = input.parse()?;

        loop {
            if input.peek(kw::requires) {
                requires.push(clause::<kw::requires>(input)?);
            } else if input.peek(kw::ensures) {
                ensures.push(clause::<kw::ensures>(input)?);
            } else {
                break;
            }
            input.parse::<syn::Token![,]>()?;
        }
        let body = input.parse()?;
        input.parse::<Option<syn::Token![,]>>()?;
        Ok(BlockContract {
            attrs: Vec::new(),
            generics,
            params,
            output,
            requires,
            ensures,
            body,
            in_place,
            span: proc_macro2::Span::call_site(),
        })
    }
}

/// A contract clause written as an attribute.
enum Clause {
    Requires,
    Ensures,
}

/// The clause `attr` is: `requires` or `ensures`, bare (taken to be ours, as on a closure) or
/// under `thrust_macros`.
fn contract_clause(attr: &syn::Attribute) -> Option<Clause> {
    match crate::own_attribute_name(attr)?.to_string().as_str() {
        "requires" => Some(Clause::Requires),
        "ensures" => Some(Clause::Ensures),
        _ => None,
    }
}

/// The names of the functions this crate's expansions extract, unique in the compilation.
fn fresh_name(location: proc_macro2::Span) -> syn::Ident {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let span = proc_macro2::Span::call_site().located_at(location);
    format_ident!(
        "{COPY_NAME_PREFIX}{}",
        NEXT.fetch_add(1, Ordering::Relaxed),
        span = span
    )
}

impl BlockContract {
    /// The result type as written, `()` when it is not.
    fn result_ty(&self) -> TokenStream {
        match &self.output {
            syn::ReturnType::Default => quote_spanned!(self.span=> ()),
            syn::ReturnType::Type(_, ty) => quote_spanned!(self.span=> #ty),
        }
    }

    /// The block expanded in place: the function it is copied into, nested at the block, and
    /// `let b = marker(); if b { the call } else { the block; let _ = b; }`. `context` is the
    /// host's under `#[thrust_macros::context]`, whose generics, where clause and `Self` the copy
    /// re-declares, and `inherited` the host's attributes the copy carries too
    /// ([`inherited_attrs`]).
    pub fn expand_in_place(
        &self,
        context: Option<&EnclosingContext>,
        inherited: &[syn::Attribute],
    ) -> TokenStream {
        if self.in_place {
            return self.nested_in_place().into_token_stream();
        }
        let name = fresh_name(self.span);
        let (copy, own_arguments) = match self.copy(&name, context, inherited) {
            Ok(copy) => copy,
            Err(e) => return e.to_compile_error(),
        };
        let callee = quote_spanned!(self.span=> #name::<#(#own_arguments),*>);
        let call = self.call(callee);
        let checks = self.type_checks();
        let result_ty = self.result_ty();
        let body = self.in_place_body();
        let branch = generated_ident("__block_contract_branch", self.span);
        let result = generated_ident("__block_contract_result", self.span);
        // resolved at this expansion (located at the call): Thrust takes the marker only from an
        // expansion of this crate, which the user's tokens, resolved where they are written,
        // cannot be
        let marker_span = proc_macro2::Span::call_site().located_at(self.span);
        let marker = quote_spanned!(marker_span=> crate::thrust_models::__block_contract_branch());
        quote_spanned! {self.span=> {
            #copy
            let #branch: bool = #marker;
            if #branch {
                // the parameters' written types are the variables' (a `let` with a
                // `PhantomData` type cannot coerce)
                if false {
                    #checks
                }
                #call
            } else {
                let #result: #result_ty = #body;
                // the end of the block in place, where its paths meet (a `PlaceMention` of the
                // marker's result in the MIR borrowck reads)
                let _ = #branch;
                #result
            }
        }}
    }

    /// The body as it runs in place: each call in it of a macro named `block_contract` (an
    /// expression or a statement) is given `@in_place` before its arguments, so that, if it is
    /// this macro, it expands to its body in place without a copy: only the copy carries the
    /// nested block's expansion and the copies do not double at each level of nesting. Which
    /// macro the call is, rustc resolves (the attribute form's expander leaves a call of another
    /// path to it), as in the copy: another macro of that name is called in
    /// both places, and is given the token here. A call in the arguments of another macro is not
    /// seen and keeps its expansion.
    fn in_place_body(&self) -> syn::Block {
        let mut body = self.body.clone();
        NestedInPlace.visit_block_mut(&mut body);
        body
    }

    /// `{ let r: R = BODY; r }`, the block in place without its copy, for a block nested in the
    /// body of another that runs in place.
    fn nested_in_place(&self) -> syn::Expr {
        let result_ty = self.result_ty();
        let body = self.in_place_body();
        let result = generated_ident("__block_contract_result", self.span);
        syn::parse_quote!({
            let #result: #result_ty = #body;
            #result
        })
    }

    /// `let _: PhantomData<T> = __type_of(&x);` (in two steps) for each parameter `x: T`, a type the block
    /// declares written `_`, as the host does not have it.
    fn type_checks(&self) -> TokenStream {
        let own: Vec<String> = self
            .generics
            .params
            .iter()
            .filter_map(|param| match param {
                syn::GenericParam::Type(ty) => Some(ty.ident.to_string()),
                _ => None,
            })
            .collect();
        let checks = self.params.iter().map(|Param { pat, ty }| {
            let ty = replace_idents(quote!(#ty), &own, &quote!(_));
            let name = &pat.ident;
            let ty_of = generated_ident("__type", self.span);
            // the variable's type is inferred first: a written type in the same `let` would be
            // the expected type of the argument, which could then coerce (`&&i64` to `&i64`)
            quote_spanned! {self.span=> {
                let #ty_of = crate::thrust_models::__type_of(&#name);
                let _: ::core::marker::PhantomData<#ty> = #ty_of;
            }}
        });
        quote_spanned!(self.span=> #(#checks)*)
    }

    /// The call of the copy `callee`: the variables by value, a `&mut` one reborrowed, and the
    /// final values of the `mut` parameters assigned back to their variables.
    fn call(&self, callee: TokenStream) -> TokenStream {
        let arguments = self.params.iter().map(|param| {
            let name = &param.pat.ident;
            match param.is_mut_ref() {
                true => quote_spanned!(self.span=> &mut *#name),
                false => quote_spanned!(self.span=> #name),
            }
        });
        let in_out: Vec<&syn::Ident> = self
            .params
            .iter()
            .filter(|param| param.pat.mutability.is_some() && !param.is_mut_ref())
            .map(|param| &param.pat.ident)
            .collect();
        if in_out.is_empty() {
            return quote_spanned!(self.span=> #callee(#(#arguments),*));
        }
        let finals: Vec<syn::Ident> = (0..in_out.len())
            .map(|i| generated_ident(&format!("__block_contract_final_{i}"), self.span))
            .collect();
        let result = generated_ident("__block_contract_result", self.span);
        quote_spanned! {self.span=>
            let (#result, #(#finals),*) = #callee(#(#arguments),*);
            #(#in_out = #finals;)*
            #result
        }
    }

    /// The function the block is copied into, named `name`, and the generic arguments a call of
    /// it gives (the host's, then `_` for each the block declares).
    fn copy(
        &self,
        name: &syn::Ident,
        context: Option<&EnclosingContext>,
        inherited: &[syn::Attribute],
    ) -> syn::Result<(TokenStream, Vec<TokenStream>)> {
        let BlockContract {
            attrs: own_attrs,
            params,
            requires,
            generics: own_generics,
            ..
        } = self;
        let (output, ensures, body) = self.in_out_form();
        // the copy is a free function: a `self` parameter is renamed in all of its text
        let has_self_param = params.iter().any(|param| param.pat.ident == "self");
        let rename = |tokens: TokenStream| match has_self_param {
            true => rename_self_value(tokens),
            false => tokens,
        };
        let param_pats: Vec<syn::PatIdent> = params
            .iter()
            .map(|param| {
                let mut pat = param.pat.clone();
                if pat.ident == "self" {
                    pat.ident = syn::Ident::new(SELF_PARAM, pat.ident.span());
                }
                pat
            })
            .collect();
        let mut param_tys: Vec<syn::Type> = params.iter().map(|param| param.ty.clone()).collect();
        let mut output: syn::ReturnType = syn::parse2(output)?;
        let mut body: syn::Block = syn::parse2(body)?;
        if has_self_param {
            SelfValueRenamer.visit_block_mut(&mut body);
        }
        let mut requires: Vec<TokenStream> = requires.iter().cloned().map(rename).collect();
        let mut ensures: Vec<TokenStream> = ensures.into_iter().map(rename).collect();
        let mut own_generics = own_generics.clone();

        let mut redeclared = redeclare_generics(context);
        if let Some(context) = context {
            let mut models = context.type_lowering().model_where_predicates();
            let in_trait_impl = matches!(
                context.outer(),
                Some(FnOuterItem::ItemImpl(item_impl)) if item_impl.trait_.is_some()
            );
            if !in_trait_impl {
                let model_eq =
                    crate::formula_fn_type_lowering::model_partial_eq_predicates(&models);
                models.extend(model_eq);
            }
            redeclared.wheres.extend(models);
        }
        let names_self = {
            let tokens =
                quote!(#(#param_tys)* #output #body #(#requires)* #(#ensures)* #own_generics);
            crate::tokens_contain_ident(&tokens, "Self")
        };
        let outer = context.and_then(EnclosingContext::outer);
        if let (true, Some(outer)) = (names_self, outer) {
            let mut self_tokens = None;
            let synthetic = redeclare_self(outer, &mut redeclared, |rewriter, wheres| {
                for ty in &mut param_tys {
                    rewriter.visit_type_mut(ty);
                }
                rewriter.visit_return_type_mut(&mut output);
                rewriter.visit_block_mut(&mut body);
                // the macros of the body (`use_lemma!`, `proof_assert!`) are tokens to it
                SelfInMacros(rewriter.to.to_token_stream()).visit_block_mut(&mut body);
                rewriter.visit_generics_mut(&mut own_generics);
                for pred in wheres {
                    rewriter.visit_where_predicate_mut(pred);
                }
                self_tokens = Some(rewriter.to.to_token_stream());
            });
            if let Some(synth) = &synthetic {
                let models = context
                    .expect("an outer item comes with a context")
                    .type_lowering()
                    .model_where_predicates_for(synth);
                redeclared.wheres.extend(models);
                finish_synthetic_self(outer, synth, &mut redeclared);
            }
            // the clauses are formulas, not Rust: `Self` in them is replaced as a token
            let to = self_tokens.expect("the rewriter is given");
            requires = requires
                .into_iter()
                .map(|t| replace_self_type(t, &to))
                .collect();
            ensures = ensures
                .into_iter()
                .map(|t| replace_self_type(t, &to))
                .collect();
        }

        let own_params = own_generics.params.iter();
        let def_params = redeclared.params.iter().map(|param| quote!(#param));
        let all_params: Vec<TokenStream> =
            def_params.chain(own_params.map(|p| quote!(#p))).collect();
        let generics = match all_params.is_empty() {
            true => quote!(),
            false => quote!(<#(#all_params),*>),
        };
        let wheres = &redeclared.wheres;
        let where_clause = match wheres.is_empty() {
            true => quote!(),
            false => quote!(where #(#wheres),*),
        };
        let context_attr = context.map(|_| quote!(#[::thrust_macros::context]));
        let params_tokens = param_pats
            .iter()
            .zip(&param_tys)
            .map(|(pat, ty)| quote!(#pat: #ty));
        let copy = quote! {
            #(#[::thrust_macros::requires(#requires)])*
            #(#[::thrust_macros::ensures(#ensures)])*
            #(#own_attrs)*
            #(#inherited)*
            #context_attr
            #[thrust::extracted_block]
            // a `mut` `&mut` parameter is written through only, which rustc takes for an unused
            // `mut`; a renamed `self` and the host's generics keep their case
            #[allow(unused_mut, non_snake_case, non_camel_case_types)]
            fn #name #generics (#(#params_tokens),*) #output #where_clause #body
        };
        let own_count = own_generics.params.len();
        let arguments = redeclared
            .arguments
            .into_iter()
            .chain((0..own_count).map(|_| quote!(_)))
            .collect();
        Ok((copy, arguments))
    }

    /// The result type, the `ensures` and the body of the extracted function of a block:
    /// with `mut` parameters it returns `(R, final values)`, the body's value being the first.
    fn in_out_form(&self) -> (TokenStream, Vec<TokenStream>, TokenStream) {
        let BlockContract {
            params,
            output,
            ensures,
            body,
            ..
        } = self;
        let result_ty = match output {
            syn::ReturnType::Default => quote_spanned!(self.span=> ()),
            syn::ReturnType::Type(_, ty) => quote_spanned!(self.span=> #ty),
        };
        let in_out: Vec<&Param> = params
            .iter()
            .filter(|param| param.pat.mutability.is_some() && !param.is_mut_ref())
            .collect();
        // A `&mut` parameter not written `mut` is not written through: its final value is its
        // value at the block's start. The spans are the parameter's, which a failure points at.
        let mut ensures = ensures.clone();
        for param in params
            .iter()
            .filter(|param| param.pat.mutability.is_none() && param.is_mut_ref())
        {
            let name = &param.pat.ident;
            ensures.push(quote_spanned!(name.span() => !#name == *#name));
        }
        if in_out.is_empty() {
            return (quote!(-> #result_ty), ensures, quote!(#body));
        }
        let types = in_out.iter().map(|param| &param.ty);
        let names: Vec<&syn::Ident> = in_out.iter().map(|param| &param.pat.ident).collect();
        let output = quote!(-> (#result_ty, #(#types),*));
        let mut projections: Vec<(&syn::Ident, TokenStream)> = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let field = syn::Index::from(i + 1);
            projections.push((name, quote!(result.#field)));
        }
        let result = syn::Ident::new("result", proc_macro2::Span::call_site());
        projections.push((&result, quote!(result.0)));
        let ensures = ensures
            .iter()
            .map(|tokens| rename_in_out(tokens.clone(), &projections))
            .collect();
        let block_result = generated_ident("__block_result", self.span);
        let body = quote_spanned!(self.span=> {
            let #block_result: #result_ty = #body;
            (#block_result, #(#names),*)
        });
        (output, ensures, body)
    }
}

/// The name a `self` parameter has in the copy, a free function.
const SELF_PARAM: &str = "__block_contract_self";

/// `tokens` with each `self` that is a value (not a path's `self::` or `::self`) renamed to
/// [`SELF_PARAM`]: the clauses, and the arguments of the body's macros, which the copy's text
/// shares with the block. A `self` of an item written in a macro's arguments is renamed too.
fn rename_self_value(tokens: TokenStream) -> TokenStream {
    crate::map_tokens(tokens, &mut |tokens, i| {
        let proc_macro2::TokenTree::Ident(ident) = &tokens[i] else {
            return None;
        };
        // `self::` and `::self` are paths; `self:` (a closure's parameter) and `f: self` are the
        // value
        let path_sep_after = crate::is_punct_at(tokens, Some(i + 1), ':')
            && crate::is_punct_at(tokens, Some(i + 2), ':');
        if ident != "self" || path_sep_after || crate::after_access(tokens, i) {
            return None;
        }
        let renamed = syn::Ident::new(SELF_PARAM, ident.span());
        Some((renamed.into_token_stream(), 1))
    })
}

/// Renames each `self` value of the copy's body to [`SELF_PARAM`]: a path `self`, and the
/// arguments of a macro as tokens ([`rename_self_value`]), but not in an item declared in the
/// body, whose `self` is its own.
struct SelfValueRenamer;

impl VisitMut for SelfValueRenamer {
    fn visit_expr_path_mut(&mut self, expr: &mut syn::ExprPath) {
        if expr.qself.is_none() && expr.path.is_ident("self") {
            let ident = &mut expr.path.segments[0].ident;
            *ident = syn::Ident::new(SELF_PARAM, ident.span());
        }
        syn::visit_mut::visit_expr_path_mut(self, expr);
    }

    fn visit_item_mut(&mut self, _: &mut syn::Item) {}

    fn visit_macro_mut(&mut self, mac: &mut syn::Macro) {
        mac.tokens = rename_self_value(std::mem::take(&mut mac.tokens));
    }
}

/// `tokens` with each `Self` replaced by `to`: `<to>::` before a path's rest, `to` elsewhere.
fn replace_self_type(tokens: TokenStream, to: &TokenStream) -> TokenStream {
    crate::map_tokens(tokens, &mut |tokens, i| match &tokens[i] {
        proc_macro2::TokenTree::Ident(ident) if ident == "Self" => {
            let before_path = crate::is_punct_at(tokens, Some(i + 1), ':');
            let replaced = match before_path {
                true => quote!(<#to>),
                false => to.clone(),
            };
            Some((replaced, 1))
        }
        _ => None,
    })
}

/// Replaces `Self` in the tokens of each macro call by the type it stands for.
struct SelfInMacros(TokenStream);

impl VisitMut for SelfInMacros {
    fn visit_macro_mut(&mut self, mac: &mut syn::Macro) {
        mac.tokens = replace_self_type(std::mem::take(&mut mac.tokens), &self.0);
    }
}

/// `tokens` with each identifier of `names` replaced by `to`.
fn replace_idents(tokens: TokenStream, names: &[String], to: &TokenStream) -> TokenStream {
    crate::map_tokens(tokens, &mut |tokens, i| match &tokens[i] {
        proc_macro2::TokenTree::Ident(ident) if names.contains(&ident.to_string()) => {
            Some((to.clone(), 1))
        }
        _ => None,
    })
}

/// A name of the expansion's own, which the tokens of the call (the body, the clauses) cannot
/// name or shadow: it resolves where the macro is defined, as a `macro_rules!` local does. It is
/// located at `location` (the block), so that a rustc error that names it is reported there, not
/// at the attribute macro that expands the call.
fn generated_ident(name: &str, location: proc_macro2::Span) -> syn::Ident {
    syn::Ident::new(name, proc_macro2::Span::mixed_site().located_at(location))
}

/// Gives `@in_place` to each call of a macro named `block_contract` that it reads, with its path
/// and attributes as written ([`BlockContract::in_place_body`]); the body of the call is the
/// macro's to read. An item declared in the body is the same item in both places and keeps its
/// calls.
struct NestedInPlace;

impl VisitMut for NestedInPlace {
    fn visit_item_mut(&mut self, _: &mut syn::Item) {}

    fn visit_macro_mut(&mut self, mac: &mut syn::Macro) {
        if !is_block_contract(&mac.path) {
            return;
        }
        let tokens = &mac.tokens;
        // at the call, where an error of another macro about the token points
        let span = syn::spanned::Spanned::span(&mac.path);
        mac.tokens = quote_spanned!(span=> @in_place #tokens);
    }
}

/// The prefix of the names of the functions blocks are copied into, which a number unique in the
/// compilation ends.
const COPY_NAME_PREFIX: &str = "__block_contract_";

/// The attributes of a host that apply to the block as well: `#[thrust::split_goals]` splits the
/// goals of the block, and `#[thrust::reveal]` (bare or with paths) reveals the opaque functions to
/// it, as it does to the host's closures.
pub fn inherited_attrs(host_attrs: &[syn::Attribute]) -> Vec<syn::Attribute> {
    let inherited: [syn::Path; 2] = [
        syn::parse_quote!(thrust::split_goals),
        syn::parse_quote!(thrust::reveal),
    ];
    host_attrs
        .iter()
        .filter(|attr| inherited.contains(attr.path()))
        .cloned()
        .collect()
}

/// The name of the macro.
const BLOCK_CONTRACT: &str = "block_contract";

/// Whether `path` is written as a call of Thrust's `block_contract!`: the bare name (a `use`; a
/// path of one segment with a leading `::` names an external crate instead) or
/// `thrust_macros::block_contract`, with or without a leading `::`. An attribute macro cannot
/// resolve a path, so another path that ends in `block_contract` is not taken as Thrust's: it is
/// left to rustc, or refused where the call carries attributes only Thrust's macro reads.
pub fn is_thrust_block_contract(path: &syn::Path) -> bool {
    is_thrust_macro_path(path, BLOCK_CONTRACT)
}

/// Whether `path` names Thrust's macro `name` as written: bare (imported, no leading `::`) or
/// `thrust_macros::<name>` with or without a leading `::`, and no generic arguments.
pub fn is_thrust_macro_path(path: &syn::Path, name: &str) -> bool {
    let names: Vec<_> = path.segments.iter().collect();
    if names.iter().any(|segment| !segment.arguments.is_none()) {
        return false;
    }
    match names.as_slice() {
        [macro_name] => path.leading_colon.is_none() && macro_name.ident == name,
        [krate, macro_name] => krate.ident == "thrust_macros" && macro_name.ident == name,
        _ => false,
    }
}

/// Whether `path` ends in `block_contract`, the name of the macros that are given `@in_place`.
pub fn is_block_contract(path: &syn::Path) -> bool {
    path.segments
        .last()
        .is_some_and(|segment| segment.ident == BLOCK_CONTRACT)
}

/// The error for attributes on a call of a path that is not Thrust's `block_contract!` as written.
pub fn foreign_path_attrs_error(path: &syn::Path) -> syn::Error {
    let written = path
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect::<Vec<_>>()
        .join("::");
    syn::Error::new_spanned(
        path,
        format!(
            "the attributes on this call are read by Thrust's `{BLOCK_CONTRACT}!` only, and an \
             attribute macro cannot tell whether `{written}` is that macro: call it as \
             `thrust_macros::{BLOCK_CONTRACT}!` or `{BLOCK_CONTRACT}!` (imported)"
        ),
    )
}

/// `tokens` with each name of `projections` that is not a field or a method (`.x`) replaced by
/// its tokens, and each `old!(x)` by `x`: the names of an `ensures` over the parameters of the
/// function a block is extracted into, read as the entry value, the final value and the
/// result of the function it returns them from.
fn rename_in_out(tokens: TokenStream, projections: &[(&syn::Ident, TokenStream)]) -> TokenStream {
    use proc_macro2::{Delimiter, Group, TokenTree};
    crate::map_tokens(tokens, &mut |tokens, i| match &tokens[i..] {
        [TokenTree::Ident(old), TokenTree::Punct(bang), TokenTree::Group(group), ..]
            if old == "old"
                && bang.as_char() == '!'
                && group.delimiter() == Delimiter::Parenthesis =>
        {
            Some((group.stream(), 3))
        }
        [TokenTree::Ident(ident), ..] if !crate::is_punct_at(tokens, i.checked_sub(1), '.') => {
            let (_, replacement) = projections.iter().find(|(name, _)| *name == ident)?;
            let group = Group::new(Delimiter::Parenthesis, replacement.clone());
            Some((TokenTree::Group(group).into(), 1))
        }
        _ => None,
    })
}

/// A call of `block_contract!` with the attributes written on it: what an attribute macro on it is
/// given, without the macro's own attribute.
pub struct AttributedCall {
    pub attrs: Vec<syn::Attribute>,
    pub mac: syn::Macro,
    /// The `;` of a call written as a statement.
    pub semi: Option<syn::Token![;]>,
}

/// Expands the contract attribute `name(attr)`, the outermost of the attributes of `call`, with
/// the call: the block nested at its place.
pub fn expand_attribute(
    name: &str,
    attr: proc_macro::TokenStream,
    call: AttributedCall,
) -> proc_macro::TokenStream {
    let AttributedCall {
        mut attrs,
        mac,
        semi,
    } = call;
    let name = format_ident!("{}", name);
    let attr = TokenStream::from(attr);
    attrs.insert(0, syn::parse_quote!(#[::thrust_macros::#name(#attr)]));
    match BlockContract::parse_attributed(&attrs, &mac) {
        Ok(contract) => {
            let block = contract.expand_in_place(None, &[]);
            quote!(#block #semi).into()
        }
        Err(e) => e.to_compile_error().into(),
    }
}

pub fn expand(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let parsed = match BlockContract::parse_tokens(input.into()) {
        Ok(parsed) => parsed,
        Err(e) => return e.to_compile_error().into(),
    };
    parsed.expand_in_place(None, &[]).into()
}
