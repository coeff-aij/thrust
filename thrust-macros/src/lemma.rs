//! Expansion of `#[thrust_macros::lemma]` and `thrust_macros::use_lemma!`.
//!
//! A lemma is an ordinary function whose contract is the statement and whose body is the proof.
//! With `#[thrust_macros::variant(e)]`, each call the body makes to the lemma itself is redirected
//! to a companion `_thrust_lemma_rec_<name>`, which has the lemma's contract. The companion
//! names the variant as a logic function of all the lemma's parameters
//! (`_thrust_lemma_variant_<name>`). The analyzer proves at each call in the lemma's own body that
//! the variant is non-negative at the parameters' values on entry and smaller at the call's
//! arguments than there (`analyze::basic_block`); it checks the rest of what makes a lemma
//! terminate (`analyze::lemma`).

use proc_macro::TokenStream;
use proc_macro2::TokenStream as TokenStream2;
use quote::{format_ident, quote, ToTokens};
use syn::visit_mut::VisitMut;

use crate::formula_fn_type_lowering::FormulaFnTypeLowering;
use crate::spec::{generic_params_tokens, generic_turbofish, has_last_segment, take_variant};

pub fn expand(item: TokenStream) -> TokenStream {
    let mut func = syn::parse_macro_input!(item as syn::ItemFn);
    // The parameters its contract (and its variant) mentions are read by it, whatever the body
    // reads.
    let attrs = func.attrs.clone();
    crate::spec::allow_unused_contract_params(&attrs, &mut func.sig.inputs, false);
    let variant = match take_variant(&mut func.attrs) {
        Ok(variant) => variant,
        Err(e) => return error_with(e, &func),
    };
    func.attrs.push(syn::parse_quote!(#[thrust::lemma]));
    // A lemma is a statement the program uses only through `use_lemma!`.
    func.attrs.push(syn::parse_quote!(#[allow(dead_code)]));
    let Some(variant) = variant else {
        return func.into_token_stream().into();
    };
    match expand_recursive(func.clone(), variant) {
        Ok(tokens) => tokens.into(),
        Err(e) => error_with(e, &func),
    }
}

fn error_with(e: syn::Error, func: &syn::ItemFn) -> TokenStream {
    let err = e.to_compile_error();
    quote! { #err #func }.into()
}

fn expand_recursive(mut func: syn::ItemFn, variant: TokenStream2) -> syn::Result<TokenStream2> {
    let params = typed_params(&func.sig)?;
    let name = func.sig.ident.clone();
    let rec_name = format_ident!("_thrust_lemma_rec_{}", name);
    let variant_name = format_ident!("_thrust_lemma_variant_{}", name);
    let wrapper_name = format_ident!("_thrust_lemma_variant_of_{}", name);
    let lint_levels = crate::spec::companion_lint_levels(&func.attrs);
    let variant_fn = variant_fn(&variant_name, &func.sig, variant, &lint_levels);
    let wrapper = variant_wrapper(&wrapper_name, &variant_name, &rec_name, &func.sig);

    RedirectSelfCalls {
        name: &name,
        rec_name: &rec_name,
    }
    .visit_block_mut(&mut func.block);

    let contract = func.attrs.iter().filter(|attr| {
        ["requires", "ensures", "_requires_ensures"]
            .iter()
            .any(|name| has_last_segment(attr, name))
    });
    let generics = generic_params_tokens(&func.sig.generics);
    let turbofish = generic_turbofish(&func.sig.generics);
    let where_clause = &func.sig.generics.where_clause;
    let output = &func.sig.output;
    let call_params = params.iter().map(|(param, ty)| quote!(#param: #ty));
    let call_args = params.iter().map(|(param, _)| param);
    Ok(quote! {
        #func

        #variant_fn
        #wrapper

        #(#contract)*
        #(#lint_levels)*
        #[thrust::lemma_rec]
        #[allow(dead_code, non_snake_case, unused_variables, path_statements)]
        fn #rec_name #generics(#(#call_params),*) #output #where_clause {
            #name #turbofish(#(#call_args),*)
        }
    })
}

/// What ties the companion to its variant: a function with the variant's `Model` bounds, as the
/// extern specification a contract makes has them, naming the companion and the variant's logic
/// function at the lemma's generics. The companion itself has only the lemma's bounds, which the
/// lemma's own body satisfies, so it cannot name the variant.
fn variant_wrapper(
    name: &syn::Ident,
    variant_name: &syn::Ident,
    rec_name: &syn::Ident,
    sig: &syn::Signature,
) -> TokenStream2 {
    let generics = generic_params_tokens(&sig.generics);
    let turbofish = generic_turbofish(&sig.generics);
    let where_clause = variant_where_clause(sig);
    quote! {
        #[allow(dead_code, non_snake_case, path_statements)]
        #[thrust::lemma_variant_wrapper]
        fn #name #generics() #where_clause {
            #[thrust::lemma_variant_obligation]
            #variant_name #turbofish;
            #[thrust::lemma_variant_companion]
            #rec_name #turbofish;
        }
    }
}

/// The lemma's own predicates and the `Model` bounds of its types.
fn variant_where_clause(sig: &syn::Signature) -> TokenStream2 {
    let model_preds = FormulaFnTypeLowering::new(sig).model_where_predicates();
    let existing = sig
        .generics
        .where_clause
        .iter()
        .flat_map(|clause| clause.predicates.iter());
    quote!(where #(#existing,)* #(#model_preds),*)
}

/// The variant as a logic function of all the lemma's parameters, with the lemma's generics, as
/// for a recursive logic function (`spec::expand_spec_fn`). The analyzer instantiates it at the
/// parameters' values on entry and at a recursive call's arguments (`analyze::basic_block`), so
/// rustc resolves the variant's names, binders and macros.
fn variant_fn(
    name: &syn::Ident,
    sig: &syn::Signature,
    variant: TokenStream2,
    lint_levels: &[syn::Attribute],
) -> TokenStream2 {
    let generics = generic_params_tokens(&sig.generics);
    let type_lowering = FormulaFnTypeLowering::new(sig);
    let model_params = type_lowering.lower_params(&sig.inputs);
    let where_clause = variant_where_clause(sig);
    let variant = crate::formula::expand(variant);
    quote! {
        #(#lint_levels)*
        #[allow(dead_code, unused_variables, non_snake_case)]
        #[thrust::formula_fn]
        #[thrust::logic]
        fn #name #generics(#model_params)
            -> impl crate::thrust_models::Model<Ty: crate::thrust_models::model::Integer>
            #where_clause
        {
            #variant
        }
    }
}

/// The parameters of a lemma with a variant, which are all named by an identifier.
fn typed_params(sig: &syn::Signature) -> syn::Result<Vec<(syn::Ident, syn::Type)>> {
    sig.inputs
        .iter()
        .map(|input| match input {
            syn::FnArg::Typed(syn::PatType { pat, ty, .. }) => match &**pat {
                syn::Pat::Ident(pat) if pat.subpat.is_none() => {
                    Ok((pat.ident.clone(), (**ty).clone()))
                }
                _ => Err(syn::Error::new_spanned(
                    pat,
                    "a parameter of a lemma with a variant is a plain identifier",
                )),
            },
            syn::FnArg::Receiver(receiver) => Err(syn::Error::new_spanned(
                receiver,
                "a lemma with a variant is a free function",
            )),
        })
        .collect()
}

/// Redirects each call `name(args)` to the companion, `rec_name(args)`. Thrust proves, at each
/// call of the companion in the lemma's own body, that the variant decreases
/// (`analyze::basic_block`); the redirected path has the span of the expansion, so that a call
/// the user writes to the companion itself is told apart.
struct RedirectSelfCalls<'a> {
    name: &'a syn::Ident,
    rec_name: &'a syn::Ident,
}

impl VisitMut for RedirectSelfCalls<'_> {
    fn visit_expr_call_mut(&mut self, call: &mut syn::ExprCall) {
        syn::visit_mut::visit_expr_call_mut(self, call);
        let syn::Expr::Path(func) = &mut *call.func else {
            return;
        };
        let Some(last) = func.path.segments.last_mut() else {
            return;
        };
        if last.ident != *self.name {
            return;
        }
        last.ident = syn::Ident::new(&self.rec_name.to_string(), proc_macro2::Span::call_site());
    }
}

/// `use_lemma!(lemma(args))`: the arguments are evaluated, and the call is made in a branch the
/// analysis takes and the program does not.
pub fn expand_use_lemma(input: TokenStream) -> TokenStream {
    let call = syn::parse_macro_input!(input as syn::ExprCall);
    expand_use_call(call)
}

/// `_use_lemma_with_context!(#outer_attr #sig; call)`, the form `#[thrust_macros::context]` rewrites a
/// `use_lemma!` into when an argument holds a `ghost!` or `choose!`: the enclosing context is
/// given to those, as to any other formula macro written in the function, and the use is expanded
/// as [`expand_use_lemma`] does.
pub fn expand_use_lemma_with_context(input: TokenStream) -> TokenStream {
    let parser = |input: syn::parse::ParseStream| {
        let context: crate::formula_fn_lifting::EnclosingContext = input.parse()?;
        let call: syn::ExprCall = input.parse()?;
        Ok((context, call))
    };
    let (context, call) = match syn::parse::Parser::parse(parser, input) {
        Ok(parsed) => parsed,
        Err(e) => return e.to_compile_error().into(),
    };
    let mut call = syn::Expr::Call(call);
    context.inject_into(&mut call);
    let syn::Expr::Call(call) = call else {
        unreachable!("the context rewrites the macros inside a call, not the call itself")
    };
    expand_use_call(call)
}

fn expand_use_call(call: syn::ExprCall) -> TokenStream {
    if let Some(closure) = quantified_closure(&call) {
        return match expand_quantified_proof(closure) {
            Ok(tokens) => tokens.into(),
            Err(e) => e.to_compile_error().into(),
        };
    }
    let func = &call.func;
    let args: Vec<syn::Ident> = (0..call.args.len())
        .map(|i| format_ident!("__thrust_proof_arg{}", i))
        .collect();
    let values = call.args.iter();
    quote! {{
        #(
            #[allow(unused_variables)]
            let #args = #values;
        )*
        if crate::thrust_models::__proof_branch() {
            #func(#(#args),*);
        }
    }}
    .into()
}

/// The closure of `use_lemma!(forall(closure))`, the quantified use of a lemma; `None` for a plain
/// `use_lemma!(lemma(args))`.
fn quantified_closure(call: &syn::ExprCall) -> Option<&syn::ExprClosure> {
    let syn::Expr::Path(func) = &*call.func else {
        return None;
    };
    if func.qself.is_some() || !func.path.is_ident("forall") || call.args.len() != 1 {
        return None;
    }
    match &call.args[0] {
        syn::Expr::Closure(closure) => Some(closure),
        _ => None,
    }
}

/// `use_lemma!(forall(|xs| lemma(args)))`: the lemma's contract at every value of the closure's
/// parameters `xs`. An argument is a parameter itself or an expression that names none, which is
/// evaluated before the branch as in `use_lemma!(lemma(args))`. The call is made in a closure of the
/// parameters, as a tuple whose type has a model, passed to a marker in the branch the analysis
/// takes and the program does not (`analyze::lemma::QuantifiedUse` reads it).
fn expand_quantified_proof(closure: &syn::ExprClosure) -> syn::Result<TokenStream2> {
    let binders = closure_binders(closure)?;
    let syn::Expr::Call(call) = &*closure.body else {
        return Err(syn::Error::new_spanned(
            &closure.body,
            "the body of `forall` in `use_lemma!` is a call of a lemma, `lemma(args)`",
        ));
    };
    let names: Vec<&syn::Ident> = binders.iter().map(|(name, _)| name).collect();
    let tys = binders.iter().map(|(_, ty)| ty);
    let mut evaluated = Vec::new();
    let mut call_args = Vec::new();
    for (i, arg) in call.args.iter().enumerate() {
        if is_binder(arg, &names) {
            call_args.push(arg.to_token_stream());
            continue;
        }
        if let Some(name) = mentioned_binder(arg.to_token_stream(), &names) {
            return Err(syn::Error::new_spanned(
                arg,
                format!(
                    "an argument of a lemma in `use_lemma!(forall(..))` is a quantified value itself \
                     or names none; this one uses `{name}`"
                ),
            ));
        }
        let temp = syn::Ident::new(
            &format!("__thrust_proof_arg{i}"),
            proc_macro2::Span::mixed_site(),
        );
        evaluated.push(quote! {
            #[allow(unused_variables)]
            let #temp = #arg;
        });
        call_args.push(temp.to_token_stream());
    }
    let func = &call.func;
    Ok(quote! {{
        #(#evaluated)*
        if crate::thrust_models::__proof_branch() {
            crate::thrust_models::__lemma_forall_marker(
                move |(#(#names,)*): (#(#tys,)*)| #func(#(#call_args),*)
            );
        }
    }})
}

/// The parameters of a quantified use's closure, each a plain identifier with its type, `_`
/// where none is written.
fn closure_binders(closure: &syn::ExprClosure) -> syn::Result<Vec<(syn::Ident, syn::Type)>> {
    if closure.inputs.is_empty() {
        return Err(syn::Error::new_spanned(
            closure,
            "`forall` in `use_lemma!` binds at least one value; write `use_lemma!(lemma(args))` otherwise",
        ));
    }
    if !matches!(closure.output, syn::ReturnType::Default) {
        return Err(syn::Error::new_spanned(
            &closure.output,
            "the closure of `forall` in `use_lemma!` has no return type",
        ));
    }
    closure
        .inputs
        .iter()
        .map(|input| {
            let (pat, ty) = match input {
                syn::Pat::Type(pt) => (&*pt.pat, (*pt.ty).clone()),
                pat => (pat, syn::parse_quote!(_)),
            };
            match pat {
                syn::Pat::Ident(ident)
                    if ident.by_ref.is_none()
                        && ident.mutability.is_none()
                        && ident.subpat.is_none() =>
                {
                    Ok((ident.ident.clone(), ty))
                }
                _ => Err(syn::Error::new_spanned(
                    pat,
                    "a value `forall` binds in `use_lemma!` is named by a plain identifier",
                )),
            }
        })
        .collect()
}

/// Whether `arg` is one of the quantified values `names`, alone.
fn is_binder(arg: &syn::Expr, names: &[&syn::Ident]) -> bool {
    let syn::Expr::Path(path) = arg else {
        return false;
    };
    path.qself.is_none()
        && path
            .path
            .get_ident()
            .is_some_and(|ident| names.contains(&ident))
}

/// A quantified value of `names` that `tokens` mentions, by its identifier anywhere in them.
fn mentioned_binder(tokens: TokenStream2, names: &[&syn::Ident]) -> Option<syn::Ident> {
    tokens.into_iter().find_map(|tree| match tree {
        proc_macro2::TokenTree::Ident(ident) => {
            names.iter().any(|name| **name == ident).then_some(ident)
        }
        proc_macro2::TokenTree::Group(group) => mentioned_binder(group.stream(), names),
        _ => None,
    })
}
