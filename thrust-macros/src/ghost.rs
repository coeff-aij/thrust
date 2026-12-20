//! Expansion of `thrust_macros::ghost!`, `thrust_macros::choose!` and their context-carrying
//! siblings `thrust_macros::_ghost_with_context!` and `thrust_macros::_choose_with_context!` into
//! a `#[thrust::formula_fn]` relating the introduced value to the ghost term, plus a marker call
//! the analyzer intercepts. A `choose!` takes a formula in place of the term, and relates the
//! value to it as `thrust_models::witness(formula, value)`: the value is a witness of it.
//!
//! The value is parameter `0`, as in an `ensures` formula function: that is the layout
//! the analyzer reads the term back with. Unlike `ensures`, it is bound to a synthetic
//! name, leaving `result` free for a term to name a live variable with.
//!
//! `ghost!(|x: i64| -> Seq<Int> { .. })` only sees concrete types.
//! `_ghost_with_context!(..)` additionally carries the enclosing generic context (see
//! [`mod@crate::formula_fn_lifting`]), so a term may name generic- and `Self`-typed
//! variables; `#[thrust_macros::context]` rewrites each `ghost!` it finds into
//! that form.

use std::sync::atomic::{AtomicUsize, Ordering};

use proc_macro::TokenStream;
use quote::{format_ident, quote, ToTokens};
use syn::FnArg;

use crate::formula_fn_lifting::{self, ClosureWithContext, EnclosingContext, LiftedFormulaFn};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

/// What the closure's body gives the value.
#[derive(Clone, Copy)]
pub enum Form {
    /// `ghost!`: the value is the term.
    Term,
    /// `choose!`: the value is a witness of the formula.
    Witness,
}

impl Form {
    fn marker(self) -> syn::Ident {
        match self {
            Form::Term => format_ident!("__ghost_marker"),
            Form::Witness => format_ident!("__choose_marker"),
        }
    }

    fn item_prefix(self) -> &'static str {
        match self {
            Form::Term => "_thrust_ghost",
            Form::Witness => "_thrust_choose",
        }
    }

    /// The body of the formula function relating `value` to the closure's `body`.
    ///
    /// `inferred_value` is whether the value's type is left to inference: its `==` then asks
    /// nothing of the types in rustc, and the analyzer compares them (`log_eq_open`).
    fn relation(self, value: &syn::Ident, body: &syn::Expr, inferred_value: bool) -> syn::Expr {
        match self {
            Form::Term if inferred_value => syn::parse_quote!(
                crate::thrust_models::log_eq_args(&#value, &(#body)).log_eq_open()
            ),
            Form::Term => {
                syn::parse_quote!(crate::thrust_models::log_eq_args(&#value, &(#body)).log_eq())
            }
            Form::Witness => syn::parse_quote!(crate::thrust_models::witness(#body, #value)),
        }
    }
}

/// Expands `ghost!(CLOSURE)` or `choose!(CLOSURE)`: a bare ghost term with no threaded context.
pub fn expand(input: TokenStream, form: Form) -> TokenStream {
    if let Some(e) = crate::loop_label::outside_context_error(&input.clone().into()) {
        return e.to_compile_error().into();
    }
    if let Some(e) = crate::scope_binders::outside_context_error(&input.clone().into()) {
        return e.to_compile_error().into();
    }
    let input = crate::formula::wrap_closure_body(input.into());
    let closure = match syn::parse2::<syn::ExprClosure>(input) {
        Ok(closure) => closure,
        Err(e) => return e.to_compile_error().into(),
    };
    match expand_ghost(&closure, None, form) {
        Ok(expr) => expr.into_token_stream().into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// Expands `_ghost_with_context!(#outer_attr #sig; CLOSURE)`, the form
/// `#[thrust_macros::context]` rewrites each `ghost!` into, or `_choose_with_context!`.
pub fn expand_with_context(input: TokenStream, form: Form) -> TokenStream {
    let input = crate::formula::wrap_closure_body(input.into());
    let ClosureWithContext { closure, context } = match syn::parse2::<ClosureWithContext>(input) {
        Ok(parsed) => parsed,
        Err(e) => return e.to_compile_error().into(),
    };
    match expand_ghost(&closure, Some(&context), form) {
        Ok(expr) => expr.into_token_stream().into(),
        Err(e) => e.to_compile_error().into(),
    }
}

fn expand_ghost(
    closure: &syn::ExprClosure,
    context: Option<&EnclosingContext>,
    form: Form,
) -> syn::Result<syn::Expr> {
    let written_ty = match &closure.output {
        syn::ReturnType::Type(_, value_ty) => Some((**value_ty).clone()),
        syn::ReturnType::Default => None,
    };
    if written_ty.is_none() && matches!(form, Form::Witness) {
        return Err(syn::Error::new_spanned(
            closure,
            "choose expression must have an explicit type, e.g. `|x: i64| -> Seq<Int> { .. }`",
        ));
    }
    if matches!(form, Form::Term) && leaves_binder_types_to_inference(closure) {
        return expand_inferred_binders(closure, written_ty.as_ref());
    }
    // Left out, the value's type is a hole the analyzer fills with the marker's value type, which
    // rustc infers from where the `Ghost<_>` is used.
    let value_ty: syn::Type = written_ty.clone().unwrap_or_else(|| {
        let hole = syn::Ident::new(
            formula_fn_lifting::GHOST_VALUE_HOLE,
            proc_macro2::Span::call_site(),
        );
        syn::parse_quote!(#hole)
    });
    let value_ty = &value_ty;

    // Synthetic, so that a term may name a live variable called `result`; mixed-site, so that the
    // user's tokens cannot name it.
    let value = syn::Ident::new("__thrust_ghost_value", proc_macro2::Span::mixed_site());
    let mut params: Vec<FnArg> = vec![syn::parse_quote!(#value: #value_ty)];
    for param in &closure.inputs {
        let syn::Pat::Type(pt) = param else {
            return Err(syn::Error::new_spanned(
                param,
                "ghost expression parameters must have explicit types, e.g. `|x: i64| ...`",
            ));
        };
        let pat = &pt.pat;
        let ty = &pt.ty;
        params.push(syn::parse_quote!(#pat: #ty));
    }

    let body = form.relation(&value, &closure.body, written_ty.is_none());

    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let name = format_ident!("{}_{}", form.item_prefix(), id);
    let LiftedFormulaFn { item, reference } = if written_ty.is_some() {
        formula_fn_lifting::lift(&name, &params, &body, context)?
    } else {
        formula_fn_lifting::lift_with_inferred_value(&name, &params, &body, context)?
    };
    let marker = form.marker();
    let marker_value_ty: syn::Type = match &written_ty {
        Some(ty) => ty.clone(),
        None => syn::parse_quote!(_),
    };

    Ok(syn::parse_quote!({
        #item

        crate::thrust_models::#marker::<_, #marker_value_ty>(#reference)
    }))
}

/// Whether a binder of `closure` is a plain name with no type: `ghost!(|i| ..)`.
fn leaves_binder_types_to_inference(closure: &syn::ExprClosure) -> bool {
    closure
        .inputs
        .iter()
        .any(|param| matches!(param, syn::Pat::Ident(_)))
}

/// `ghost!(|i, v: T| ..)` with a binder whose type is left out: the formula is a
/// `#[thrust::formula_fn]` closure in dead code of the host body, as `closure!` writes its clauses
/// (`closure::inferred_clauses`), so that rustc gives each binder the type of the live variable it
/// names (`ghost_formula::same_type`) and the closure its parameters' models through the `Fn`
/// bound of `ghost_formula::formulaN`. Dead code reaches neither the MIR the analyzer reads nor
/// the borrow checker, so a variable moved before the term is still named; the live marker
/// carries the closure's type, and the closure is the formula the analyzer reads. The closure
/// is in the host body, so the generics in scope need no context.
fn expand_inferred_binders(
    closure: &syn::ExprClosure,
    written_ty: Option<&syn::Type>,
) -> syn::Result<syn::Expr> {
    const MAX_BINDERS: usize = 8;
    if closure.inputs.len() > MAX_BINDERS {
        return Err(syn::Error::new_spanned(
            &closure.inputs,
            format!("a `ghost!` that leaves binder types out takes at most {MAX_BINDERS} binders"),
        ));
    }
    let mixed = proc_macro2::Span::mixed_site();
    let value = syn::Ident::new("__thrust_ghost_value", mixed);
    let value_witness = syn::Ident::new("__thrust_ghost_value_ty", mixed);
    let closure_witness = syn::Ident::new("__thrust_ghost_formula_ty", mixed);
    let mut pats = Vec::new();
    let mut witnesses = Vec::new();
    let mut witness_decls = Vec::new();
    let mut unifications = Vec::new();
    for (i, param) in closure.inputs.iter().enumerate() {
        let witness = syn::Ident::new(&format!("__thrust_ghost_binder_ty{i}"), mixed);
        match param {
            syn::Pat::Type(pt) => {
                let ty = &pt.ty;
                witness_decls.push(quote!(let #witness: ::core::marker::PhantomData<#ty> = ::core::marker::PhantomData;));
                let syn::Pat::Ident(pi) = &*pt.pat else {
                    return Err(syn::Error::new_spanned(
                        &pt.pat,
                        "a binder of a `ghost!` that leaves another binder's type out is a plain \
                         variable name",
                    ));
                };
                let ident = &pi.ident;
                unifications.push(
                    quote!(crate::thrust_models::ghost_formula::same_type(&#witness, &#ident);),
                );
                pats.push(pt.pat.to_token_stream());
            }
            syn::Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => {
                let ident = &pi.ident;
                witness_decls.push(quote!(let #witness = ::core::marker::PhantomData;));
                unifications.push(
                    quote!(crate::thrust_models::ghost_formula::same_type(&#witness, &#ident);),
                );
                pats.push(ident.to_token_stream());
            }
            _ => return Err(syn::Error::new_spanned(
                param,
                "a ghost binder whose type is left out must be a plain variable name, which the \
                     type is taken from; write the type of another pattern",
            )),
        }
        witnesses.push(witness);
    }
    let value_decl = match written_ty {
        Some(ty) => {
            quote!(let #value_witness: ::core::marker::PhantomData<#ty> = ::core::marker::PhantomData;)
        }
        None => quote!(let #value_witness = ::core::marker::PhantomData;),
    };
    let relation = Form::Term.relation(&value, &closure.body, written_ty.is_none());
    let helper = format_ident!("formula{}", closure.inputs.len());
    Ok(syn::parse_quote!({
        #value_decl
        let #closure_witness = ::core::marker::PhantomData;
        #(#witness_decls)*
        #[allow(unreachable_code, unused_variables, non_snake_case)]
        '__thrust_ghost_dead: {
            break '__thrust_ghost_dead;
            #(#unifications)*
            crate::thrust_models::ghost_formula::#helper(
                &#value_witness,
                &#closure_witness,
                #(&#witnesses,)*
                #[thrust::formula_fn]
                |#value, #(#pats),*| -> bool { #relation },
            );
        }
        crate::thrust_models::__ghost_closure_marker(#closure_witness, #value_witness)
    }))
}
