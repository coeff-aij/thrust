//! Expansion of `thrust_macros::closure!`, which attaches an explicit
//! `requires`/`ensures` specification to a closure expression.
//!
//! ```ignore
//! let f = thrust_macros::closure!(
//!     captures(n: i32),
//!     requires(x > 0),
//!     ensures(result > x + n),
//!     |x: i32| -> i32 { x + n + 1 },
//! );
//! ```
//!
//! The clauses are written inside the macro, or as attributes on the closure expression
//! (`#[thrust_macros::requires(..)] #[thrust_macros::ensures(..)] #[thrust_macros::captures(..)]
//! |x: i32| -> i32 { .. }`; the driver enables `stmt_expr_attributes` and `proc_macro_hygiene`).
//! An attribute form is read into the specification the clauses give
//! ([`expand_attributed`]) and expanded as `closure!` is, in one step; the closure keeps its other
//! attributes. The expansion prepends
//! `#[thrust::formula_fn]` companions and
//! `#[thrust::requires_path]` / `#[thrust::ensures_path]` path statements to the
//! closure body — the markers the plugin already reads for named `fn` specs (see
//! `spec.rs`). Each clause is optional (an omitted one leaves that side inferred)
//! and may be repeated, in which case its predicates are conjoined.
//!
//! Each parameter is typed; its pattern may destructure tuples, tuple structs and shared
//! references, and skip a part with `_` (`|&(_, x): &(i64, i64)|`), and a clause names what it
//! binds. Where match ergonomics sees through a reference (`|(_, y): &(i64, i64)|`), the name is
//! bound to a reference, as in the body (`*y`).
//!
//! `captures` restates the captured variables a clause wants to name, with the types
//! they are captured by the closure. Only the ones a clause names need restating, and
//! in any order: the plugin matches them against the closure's real captures by name.
//! A shared reference `x` that the body uses through a deref (`x[i]`, `x.f()`), which rustc
//! captures as `*x`, is named `x`; its type is `x`'s, behind the closure's state as for any
//! other capture (`&mut` of it in an `FnMut` closure). The kind is the one rustc gives the
//! closure, which it takes from the bound of the parameter the closure is passed to, when there
//! is one: a closure passed straight to `F: FnMut` is `FnMut` even if its body only reads its
//! captures. The plugin rejects a restated type that differs from the closure's other than in
//! shared references and boxes, which the query erases.
//!
//! `hist_inv` gives the relation `hist_inv!` holds between two states of an `FnMut` closure, in
//! place of the one derived from its captures, which says nothing of a capture taken by value.
//! It reads a capture `x` as `*x` at the first state and `!x` at the second, as `ensures` reads
//! the receiver's current and final state. The analyzer checks it reflexive and transitive,
//! and each call's postcondition includes it.
//!
//! Under `#[thrust_macros::context]` a clause sees the enclosing function's generics, so a
//! closure in a generic function can name generic-typed captures; without it a clause sees no
//! generic or `Self` context.

use proc_macro::TokenStream;
use proc_macro2::TokenStream as TokenStream2;
use quote::{quote, ToTokens};
use syn::{
    parenthesized,
    parse::{Parse, ParseStream},
    FnArg,
};

use crate::formula_fn_lifting::{self, EnclosingContext, LiftedFormulaFn};
use crate::FormulaFnTypeLowering;
use thrust_spec_syntax::closure_clauses::{clause_of_attribute, leaves_types_to_inference};

mod kw {
    syn::custom_keyword!(captures);
    syn::custom_keyword!(requires);
    syn::custom_keyword!(ensures);
    syn::custom_keyword!(hist_inv);
}

struct ClosureSpec {
    captures: Vec<FnArg>,
    requires: Vec<TokenStream2>,
    ensures: Vec<TokenStream2>,
    hist_inv: Vec<TokenStream2>,
    closure: syn::ExprClosure,
}

impl Parse for ClosureSpec {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut captures = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut hist_inv = Vec::new();

        loop {
            if input.peek(kw::captures) {
                input.parse::<kw::captures>()?;
                let content;
                parenthesized!(content in input);
                captures.extend(content.parse_terminated(FnArg::parse, syn::Token![,])?);
            } else {
                let clause = if input.peek(kw::requires) {
                    input.parse::<kw::requires>()?;
                    &mut requires
                } else if input.peek(kw::ensures) {
                    input.parse::<kw::ensures>()?;
                    &mut ensures
                } else if input.peek(kw::hist_inv) {
                    input.parse::<kw::hist_inv>()?;
                    &mut hist_inv
                } else {
                    break;
                };
                let content;
                parenthesized!(content in input);
                clause.push(content.parse()?);
            }
            input.parse::<Option<syn::Token![,]>>()?;
        }

        let closure: syn::ExprClosure = input.parse()?;
        input.parse::<Option<syn::Token![,]>>()?;

        Ok(Self {
            captures,
            requires,
            ensures,
            hist_inv,
            closure,
        })
    }
}

pub fn expand(input: TokenStream) -> TokenStream {
    let spec = match syn::parse::<ClosureSpec>(input) {
        Ok(spec) => spec,
        Err(e) => return e.to_compile_error().into(),
    };
    match expand_closure(spec, None) {
        Ok(expr) => expr.into_token_stream().into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// A `closure!` with the enclosing context `#[thrust_macros::context]` threads in.
struct ClosureSpecWithContext {
    context: EnclosingContext,
    spec: ClosureSpec,
}

impl Parse for ClosureSpecWithContext {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let context = input.parse()?;
        let spec = input.parse()?;
        Ok(Self { context, spec })
    }
}

/// Expands `_closure_with_context!(#outer_attr #sig; SPEC)`, the form
/// `#[thrust_macros::context]` rewrites each `closure!` into.
pub fn expand_with_context(input: TokenStream) -> TokenStream {
    let ClosureSpecWithContext { context, spec } = match syn::parse(input) {
        Ok(parsed) => parsed,
        Err(e) => return e.to_compile_error().into(),
    };
    match expand_closure(spec, Some(&context)) {
        Ok(expr) => expr.into_token_stream().into(),
        Err(e) => e.to_compile_error().into(),
    }
}

fn expand_closure(
    spec: ClosureSpec,
    context: Option<&EnclosingContext>,
) -> syn::Result<syn::ExprClosure> {
    let ClosureSpec {
        captures,
        requires,
        ensures,
        hist_inv,
        mut closure,
    } = spec;

    let upvars = upvars_param(&captures)?;
    if leaves_types_to_inference(&closure, !ensures.is_empty()) {
        // The clauses go into the body as closures typed by inference (`inferred_clauses`);
        // `hist_inv` names only the typed captures and keeps its companion.
        if let Some(context) = context {
            context.inject_into(&mut closure.body);
        }
        let result_local = syn::Ident::new("__thrust_result", proc_macro2::Span::mixed_site());
        let clauses = inferred_clauses(&closure, &upvars, requires, ensures, &result_local)?;
        let hist_inv_only = [Vec::new(), Vec::new(), hist_inv];
        let prelude = match context {
            Some(context) => {
                context_companions(context, &upvars, &[], &closure.output, hist_inv_only)?
            }
            None => typed_companions(&upvars, &[], &closure.output, hist_inv_only),
        };
        append_dead_clauses(&mut closure, &result_local, clauses);
        splice_prelude(&mut closure, prelude);
        return Ok(closure);
    }
    let mut arg_params: Vec<FnArg> = Vec::new();
    for param in &closure.inputs {
        let syn::Pat::Type(pt) = param else {
            unreachable!("checked by `leaves_types_to_inference`");
        };
        let pat = &pt.pat;
        let ty = &pt.ty;
        arg_params.push(syn::parse_quote!(#pat: #ty));
    }

    if let Some(context) = context {
        // A spec macro in the body (a closure in this closure) gets the same context.
        context.inject_into(&mut closure.body);
        let prelude = context_companions(
            context,
            &upvars,
            &arg_params,
            &closure.output,
            [requires, ensures, hist_inv],
        )?;
        splice_prelude(&mut closure, prelude);
        return Ok(closure);
    }

    let prelude = typed_companions(
        &upvars,
        &arg_params,
        &closure.output,
        [requires, ensures, hist_inv],
    );
    splice_prelude(&mut closure, prelude);
    Ok(closure)
}

/// The companions of the clauses `[requires, ensures, hist_inv]` as items in the closure's body,
/// with every parameter typed.
fn typed_companions(
    upvars: &FnArg,
    arg_params: &[FnArg],
    output: &syn::ReturnType,
    [requires, ensures, hist_inv]: [Vec<TokenStream2>; 3],
) -> Vec<TokenStream2> {
    // The lowering reads generics off a signature to spot `Fn`-bounded type params; a
    // clause has none of its own.
    let spec_sig: syn::Signature = syn::parse_quote!(fn closure_spec());
    let type_lowering = FormulaFnTypeLowering::new(&spec_sig);
    // A closure's parameters are `[upvars, arg1, .., argN]`. The companions take the
    // upvars in that same leading position, so their parameters line up with the
    // closure's.
    let upvars_model = type_lowering.lower_params([upvars]);
    let arg_models = type_lowering.lower_params(arg_params);

    let mut prelude: Vec<TokenStream2> = Vec::new();
    if let Some(body) = conjoin(requires) {
        prelude.push(quote! {
            #[allow(unused_variables, non_snake_case)]
            #[thrust::formula_fn]
            fn _thrust_closure_requires(
                #[thrust::closure_upvars] #upvars_model,
                #arg_models
            ) -> bool {
                #body
            }

            #[thrust::requires_path]
            _thrust_closure_requires;
        });
    }
    if let Some(body) = conjoin(ensures) {
        let ret_model = type_lowering.lower_return_type(output);
        prelude.push(quote! {
            #[allow(unused_variables, non_snake_case)]
            #[thrust::formula_fn]
            fn _thrust_closure_ensures(
                result: #ret_model,
                #[thrust::closure_upvars] #upvars_model,
                #arg_models
            ) -> bool {
                #body
            }

            #[thrust::ensures_path]
            _thrust_closure_ensures;
        });
    }
    if let Some(body) = conjoin(hist_inv) {
        prelude.push(quote! {
            #[allow(unused_variables, non_snake_case)]
            #[thrust::formula_fn]
            fn _thrust_closure_hist_inv(
                #[thrust::closure_upvars] #upvars_model
            ) -> bool {
                #body
            }

            #[thrust::hist_inv_path]
            _thrust_closure_hist_inv;
        });
    }
    prelude
}

/// The companions of the clauses `[requires, ensures, hist_inv]` lifted with the enclosing
/// generics, each referred to with them as arguments.
fn context_companions(
    context: &EnclosingContext,
    upvars: &FnArg,
    arg_params: &[FnArg],
    output: &syn::ReturnType,
    [requires, ensures, hist_inv]: [Vec<TokenStream2>; 3],
) -> syn::Result<Vec<TokenStream2>> {
    let upvars: FnArg = {
        let FnArg::Typed(pt) = upvars else {
            unreachable!("upvars_param builds a typed parameter");
        };
        let (pat, ty) = (&pt.pat, &pt.ty);
        syn::parse_quote!(#[thrust::closure_upvars] #pat: #ty)
    };
    let mut prelude = Vec::new();
    let mut lift = |name: &str, params: Vec<FnArg>, body: TokenStream2, marker: TokenStream2| {
        let name = quote::format_ident!("{}", name);
        let body: syn::Expr = syn::parse2(body)?;
        let LiftedFormulaFn { item, reference } =
            formula_fn_lifting::lift(&name, &params, &body, Some(context))?;
        prelude.push(quote! {
            #item

            #marker
            #reference;
        });
        syn::Result::Ok(())
    };
    if let Some(body) = conjoin(requires) {
        let params = std::iter::once(upvars.clone())
            .chain(arg_params.iter().cloned())
            .collect();
        lift(
            "_thrust_closure_requires",
            params,
            body,
            quote!(#[thrust::requires_path]),
        )?;
    }
    if let Some(body) = conjoin(ensures) {
        let syn::ReturnType::Type(_, ret) = output else {
            unreachable!("`ensures` with no return type goes to `inferred_clauses`");
        };
        let result: FnArg = syn::parse_quote!(result: #ret);
        let params = [result, upvars.clone()]
            .into_iter()
            .chain(arg_params.iter().cloned())
            .collect();
        lift(
            "_thrust_closure_ensures",
            params,
            body,
            quote!(#[thrust::ensures_path]),
        )?;
    }
    if let Some(body) = conjoin(hist_inv) {
        lift(
            "_thrust_closure_hist_inv",
            vec![upvars],
            body,
            quote!(#[thrust::hist_inv_path]),
        )?;
    }
    Ok(prelude)
}

fn splice_prelude(closure: &mut syn::ExprClosure, prelude: Vec<TokenStream2>) {
    // Splice into the body's own block rather than nesting it inside a new one, which
    // would warn `unused_braces`. A block carrying a label or attributes has to stay
    // whole, so it becomes the tail expression of the new block instead.
    let body_stmts = match *closure.body {
        syn::Expr::Block(ref block) if block.attrs.is_empty() && block.label.is_none() => {
            block.block.stmts.clone()
        }
        ref body => vec![syn::Stmt::Expr(body.clone(), None)],
    };
    closure.body = Box::new(syn::parse_quote!({
        #(#prelude)*
        #(#body_stmts)*
    }));
}

/// The largest closure arity `thrust_models::closure_contract` has helpers for.
const MAX_INFERRED_ARITY: usize = 8;

/// The `requires` and `ensures` of a closure that leaves types to inference, as statements for
/// the dead end of its body ([`append_dead_clauses`]), as Creusot writes a closure's clauses
/// as closures in its body (`creusot-std-proc/src/creusot/specs.rs`).
///
/// Each clause is a `#[thrust::formula_fn]` closure with the parameters of a companion,
/// `[result, upvars, arg1, .., argN]`, passed to a helper of `thrust_models::closure_contract`
/// together with a witness of each argument's type: `type_of(&x)` for an untyped `x`,
/// `PhantomData::<T>` for a written `T`. The helper's `Fn` bound gives the clause's parameters
/// their models, as rustc deduces a closure argument's signature from the bound of the
/// parameter it is passed to once the other arguments are checked. The `ensures` helper takes
/// the result type from `result_local`, which [`append_dead_clauses`] gives the body's type.
fn inferred_clauses(
    closure: &syn::ExprClosure,
    upvars: &FnArg,
    requires: Vec<TokenStream2>,
    ensures: Vec<TokenStream2>,
    result_local: &syn::Ident,
) -> syn::Result<Vec<TokenStream2>> {
    if closure.inputs.len() > MAX_INFERRED_ARITY {
        return Err(syn::Error::new_spanned(
            &closure.inputs,
            format!(
                "a closure contract leaves its types to inference for at most \
                 {MAX_INFERRED_ARITY} parameters; write the types"
            ),
        ));
    }
    let mut witnesses: Vec<TokenStream2> = Vec::new();
    let mut pats: Vec<TokenStream2> = Vec::new();
    for param in &closure.inputs {
        match param {
            syn::Pat::Type(pt) => {
                let ty = &pt.ty;
                witnesses.push(quote!(::core::marker::PhantomData::<#ty>));
                pats.push(pt.pat.to_token_stream());
            }
            syn::Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => {
                let ident = &pi.ident;
                witnesses.push(quote!(crate::thrust_models::closure_contract::type_of(&#ident)));
                pats.push(ident.to_token_stream());
            }
            _ => {
                return Err(syn::Error::new_spanned(
                    param,
                    "a closure parameter whose type is left out must be a plain variable name, \
                     which the type is taken from; write the type of a `_` or another pattern",
                ))
            }
        }
    }
    let spec_sig: syn::Signature = syn::parse_quote!(fn closure_spec());
    let upvars_model = FormulaFnTypeLowering::new(&spec_sig).lower_params([upvars]);
    let arity = closure.inputs.len();
    let allow = quote!(#[allow(unreachable_code, unused_variables, non_snake_case)]);
    let mut clauses = Vec::new();
    if let Some(body) = conjoin(requires) {
        let helper = quote::format_ident!("requires{}", arity);
        clauses.push(quote! {
            #allow
            #[thrust::requires_path]
            crate::thrust_models::closure_contract::#helper(
                #(#witnesses,)*
                #[thrust::formula_fn]
                |#[thrust::closure_upvars] #upvars_model, #(#pats),*| -> bool { #body },
            );
        });
    }
    if let Some(body) = conjoin(ensures) {
        let helper = quote::format_ident!("ensures{}", arity);
        clauses.push(quote! {
            #allow
            #[thrust::ensures_path]
            crate::thrust_models::closure_contract::#helper(
                crate::thrust_models::closure_contract::type_of(&#result_local),
                #(#witnesses,)*
                #[thrust::formula_fn]
                |result, #[thrust::closure_upvars] #upvars_model, #(#pats),*| -> bool { #body },
            );
        });
    }
    Ok(clauses)
}

/// Rewrites the body of `closure` into a labelled block that breaks with the body's value, and
/// puts after the break `result_local`, given the body's type by a second break, and `clauses`:
/// they are type checked, but dead code reaches neither the MIR the analyzer reads nor the
/// borrow checker, which runs after `SimplifyCfg` removes it. A labelled block rather than a
/// `return`, which leaves the result type of a closure bound to a `let` before its call `()`
/// where the body's type is not yet known. The body's values drop in the same order as before:
/// the temporaries of a `break` operand drop as those of a tail expression do.
fn append_dead_clauses(
    closure: &mut syn::ExprClosure,
    result_local: &syn::Ident,
    clauses: Vec<TokenStream2>,
) {
    let label = syn::Lifetime {
        apostrophe: proc_macro2::Span::mixed_site(),
        ident: syn::Ident::new("__thrust_body", proc_macro2::Span::mixed_site()),
    };
    let allow = quote!(#[allow(unreachable_code, unused_variables)]);
    let body = &closure.body;
    closure.body = Box::new(syn::parse_quote!(#label: {
        break #label #body;
        #allow
        let #result_local;
        #allow
        break #label #result_local;
        #(#clauses)*
        #allow
        break #label #result_local;
    }));
}

/// The companion parameter holding the closure's upvars: a tuple of the captures a
/// clause names, which the plugin matches up with the real upvars by name.
fn upvars_param(captures: &[FnArg]) -> syn::Result<FnArg> {
    let mut names = Vec::new();
    let mut tys = Vec::new();
    for capture in captures {
        let FnArg::Typed(capture) = capture else {
            return Err(syn::Error::new_spanned(
                capture,
                "closure! captures are written as `name: Type`",
            ));
        };
        names.push(&capture.pat);
        tys.push(&capture.ty);
    }
    Ok(syn::parse_quote!((#(#names,)*): (#(#tys,)*)))
}

fn conjoin(preds: Vec<TokenStream2>) -> Option<TokenStream2> {
    preds
        .into_iter()
        .map(|pred| {
            let pred = crate::formula::expand(pred);
            quote!((#pred))
        })
        .reduce(|acc, pred| quote!(#acc && #pred))
}

impl ClosureSpec {
    /// The specification the clause attributes of `closure` state, in the order they are
    /// written. Its other attributes stay on the closure, which the expansion returns with them.
    fn from_attributes(mut closure: syn::ExprClosure) -> syn::Result<Self> {
        let mut spec = ClosureSpec {
            captures: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            hist_inv: Vec::new(),
            closure: syn::parse_quote!(|| ()),
        };
        let mut others = Vec::new();
        for attr in std::mem::take(&mut closure.attrs) {
            let Some(clause) = clause_of_attribute(&attr) else {
                others.push(attr);
                continue;
            };
            let tokens = attr.meta.require_list()?.tokens.clone();
            match clause {
                "captures" => spec.captures.extend(syn::parse::Parser::parse2(
                    syn::punctuated::Punctuated::<FnArg, syn::Token![,]>::parse_terminated,
                    tokens,
                )?),
                "requires" => spec.requires.push(tokens),
                "ensures" => spec.ensures.push(tokens),
                _ => spec.hist_inv.push(tokens),
            }
        }
        closure.attrs = others;
        spec.closure = closure;
        Ok(spec)
    }
}

/// Whether `closure` carries a clause attribute.
pub fn has_clause_attribute(closure: &syn::ExprClosure) -> bool {
    closure
        .attrs
        .iter()
        .any(|attr| clause_of_attribute(attr).is_some())
}

/// The closure `closure`, which carries clause attributes, expands to, with the context of
/// `#[thrust_macros::context]` when it is under one: the expansion of `closure!` with the same
/// clauses.
pub fn expand_attributed(
    closure: syn::ExprClosure,
    context: Option<&EnclosingContext>,
) -> syn::Result<syn::ExprClosure> {
    // The clause attributes are read here and gone from the expansion, so rustc never resolves
    // the paths they were written with, and an import used only by them (`use
    // thrust_macros::ensures;` for the `#[ensures]` that follows a `#[requires]`) would warn as
    // unused. A `use` of each path keeps it used, as it is for the same attributes on a function.
    let written: Vec<syn::Path> = closure
        .attrs
        .iter()
        .filter(|attr| clause_of_attribute(attr).is_some())
        .map(|attr| attr.path().clone())
        .collect();
    let mut expansion = expand_closure(ClosureSpec::from_attributes(closure)?, context)?;
    let uses = written
        .iter()
        .map(|path| quote!(#[allow(unused_imports)] use #path as _;))
        .collect();
    splice_prelude(&mut expansion, uses);
    Ok(expansion)
}

/// What a clause attribute is written on.
pub enum Subject {
    Closure(syn::ExprClosure),
    /// A call of `block_contract!`, whose contract `requires` and `ensures` give.
    BlockContract(crate::block_contract::AttributedCall),
    Other,
}

/// Whether `item`, the tokens an attribute macro is given, is a closure expression or a call of
/// `block_contract!` (with the attributes written below the macro's own). A syntax error in a
/// closure is reported as one.
pub fn parse_subject(item: TokenStream) -> syn::Result<Subject> {
    use syn::parse::Parser as _;
    let parse = |input: ParseStream| -> syn::Result<Subject> {
        let attrs = input.call(syn::Attribute::parse_outer)?;
        let starts_closure = input.peek(syn::Token![|])
            || input.peek(syn::Token![move])
            || input.peek(syn::Token![static])
            || input.peek(syn::Token![async])
                && (input.peek2(syn::Token![|]) || input.peek2(syn::Token![move]));
        if starts_block_contract(input) {
            let mac: syn::Macro = input.parse()?;
            let semi = input.parse()?;
            return Ok(Subject::BlockContract(
                crate::block_contract::AttributedCall { attrs, mac, semi },
            ));
        }
        if !starts_closure {
            input.parse::<TokenStream2>()?;
            return Ok(Subject::Other);
        }
        let mut closure: syn::ExprClosure = input.parse()?;
        closure.attrs = attrs;
        // Where the closure is an argument followed by another, rustc hands over the comma too;
        // the expansion replaces the closure only, as the comma stays in the call's tokens.
        input.parse::<Option<syn::Token![,]>>()?;
        Ok(Subject::Closure(closure))
    };
    parse.parse(item)
}

/// Whether `input` starts with a call of `block_contract!`.
fn starts_block_contract(input: ParseStream) -> bool {
    let fork = input.fork();
    fork.call(syn::Path::parse_mod_style)
        .is_ok_and(|path| crate::block_contract::is_thrust_block_contract(&path))
        && fork.peek(syn::Token![!])
}

/// Expands the clause attribute `name(attr)` written on `closure`, the outermost of its
/// attributes, as `closure!` expands the same clauses.
pub fn expand_attribute(
    name: &str,
    attr: TokenStream,
    mut closure: syn::ExprClosure,
) -> TokenStream {
    let name = quote::format_ident!("{}", name);
    let attr = TokenStream2::from(attr);
    closure
        .attrs
        .insert(0, syn::parse_quote!(#[::thrust_macros::#name(#attr)]));
    match expand_attributed(closure, None) {
        Ok(expansion) => expansion.into_token_stream().into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// A compile error at the attribute, with the parse error of what it is written on if any.
pub fn error(message: &str, detail: Option<syn::Error>) -> TokenStream {
    let detail = detail.map(|e| format!(": {e}")).unwrap_or_default();
    syn::Error::new(proc_macro2::Span::call_site(), format!("{message}{detail}"))
        .to_compile_error()
        .into()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn closure(src: &str) -> syn::ExprClosure {
        let syn::Expr::Closure(closure) = syn::parse_str::<syn::Expr>(src).unwrap() else {
            panic!("not a closure: {src}");
        };
        closure
    }

    fn spec(src: &str) -> syn::Result<ClosureSpec> {
        ClosureSpec::from_attributes(closure(src))
    }

    fn strings(tokens: &[TokenStream2]) -> Vec<String> {
        tokens.iter().map(|tokens| tokens.to_string()).collect()
    }

    #[test]
    fn clauses_keep_their_order_and_duplicates() {
        let spec = spec(
            "#[thrust_macros::requires(a)] #[thrust_macros::ensures(b)] \
             #[thrust_macros::requires(c)] #[thrust_macros::captures(n: i32)] |x: i32| -> i32 { x }",
        )
        .unwrap();
        assert_eq!(strings(&spec.requires), ["a", "c"]);
        assert_eq!(strings(&spec.ensures), ["b"]);
        assert_eq!(spec.captures.len(), 1);
        assert!(spec.closure.attrs.is_empty());
    }

    #[test]
    fn closure_hist_inv_is_the_hist_inv_clause() {
        let spec = spec("#[thrust_macros::closure_hist_inv(true)] |x: i32| x").unwrap();
        assert_eq!(strings(&spec.hist_inv), ["true"]);
    }

    #[test]
    fn a_bare_name_is_ours_and_another_path_is_not() {
        assert!(has_clause_attribute(&closure(
            "#[requires(true)] |x: i32| x"
        )));
        assert!(!has_clause_attribute(&closure(
            "#[other::requires(true)] |x: i32| x"
        )));
        assert!(!has_clause_attribute(&closure("|x: i32| x")));
    }

    fn expanded(src: &str) -> syn::Result<String> {
        let spec: ClosureSpec = syn::parse_str(src).unwrap();
        Ok(expand_closure(spec, None)?.into_token_stream().to_string())
    }

    #[test]
    fn attributed_closure_names_the_paths_of_its_attributes() {
        let closure =
            closure("#[requires(true)] #[thrust_macros::ensures(true)] |x: i32| -> i32 { x }");
        let out = expand_attributed(closure, None)
            .unwrap()
            .into_token_stream()
            .to_string();
        assert!(out.contains("use requires as _"), "{out}");
        assert!(out.contains("use thrust_macros :: ensures as _"), "{out}");
    }

    #[test]
    fn renamed_import_is_not_a_clause_attribute() {
        let renamed = closure("#[requires(true)] #[ens(true)] |x: i32| -> i32 { x }");
        let out = expand_attributed(renamed, None)
            .unwrap()
            .into_token_stream()
            .to_string();
        assert!(out.contains("use requires as _"), "{out}");
        assert!(!out.contains("ens as _"), "{out}");
        assert!(!has_clause_attribute(&closure("#[ens(true)] |x: i32| x")));
    }

    #[test]
    fn typed_closure_keeps_companion_items() {
        let out =
            expanded("requires(x > 0), ensures(result > x), |x: i32| -> i32 { x + 1 }").unwrap();
        assert!(out.contains("fn _thrust_closure_requires"), "{out}");
        assert!(out.contains("fn _thrust_closure_ensures"), "{out}");
        assert!(!out.contains("closure_contract"), "{out}");
    }

    #[test]
    fn untyped_closure_puts_clauses_after_the_break_out_of_its_body() {
        let out = expanded("requires(x > 0), ensures(result > x), |x, y: i32| x + y").unwrap();
        assert!(!out.contains("fn _thrust_closure_requires"), "{out}");
        let ret = out.find("break '__thrust_body x + y ;").expect(&out);
        let requires = out.find("closure_contract :: requires2").expect(&out);
        let ensures = out
            .find("closure_contract :: ensures2 (crate :: thrust_models :: closure_contract :: type_of (& __thrust_result)")
            .expect(&out);
        assert!(ret < requires && requires < ensures, "{out}");
        assert!(out.contains("type_of (& x)"), "{out}");
        assert!(out.contains("PhantomData :: < i32 >"), "{out}");
    }

    #[test]
    fn ensures_without_return_type_is_inferred() {
        let out = expanded("ensures(result > x), |x: i32| x + 1").unwrap();
        assert!(out.contains("closure_contract :: ensures1"), "{out}");
    }

    #[test]
    fn untyped_destructuring_is_an_error() {
        let err = expanded("requires(a > 0), |(a, b)| a + b").unwrap_err();
        assert!(err.to_string().contains("plain variable name"), "{err}");
    }

    #[test]
    fn untyped_wildcard_is_an_error() {
        let err = expanded("requires(true), |_| 1").unwrap_err();
        assert!(err.to_string().contains("type of a `_`"), "{err}");
    }

    #[test]
    fn another_attribute_stays_on_the_closure() {
        let spec =
            spec("#[inline] #[thrust_macros::requires(true)] #[allow(unused)] |x: i32| x").unwrap();
        let kept: Vec<String> = spec
            .closure
            .attrs
            .iter()
            .map(|attr| attr.to_token_stream().to_string())
            .collect();
        assert_eq!(kept, ["# [inline]", "# [allow (unused)]"]);
    }
}
