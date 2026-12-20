//! Expansion of `#[thrust_macros::requires]`, `#[thrust_macros::ensures]`,
//! `#[thrust_macros::predicate]`, and the internal `_requires_ensures` glue.
//!
//! `requires`/`ensures` accumulate their predicates into a single
//! `_requires_ensures` attribute, which expands into `#[thrust::formula_fn]`
//! companions (over `Model::Ty` parameters) plus an extern-spec wrapper that
//! references them.

use proc_macro::TokenStream;
use proc_macro2::{Group, Ident, TokenStream as TokenStream2, TokenTree};
use quote::{format_ident, quote, ToTokens};
use syn::{
    parse_macro_input, punctuated::Punctuated, FnArg, GenericParam, Generics, WherePredicate,
};

use thrust_spec_syntax::names::{has_role, Role};

use crate::{apit, fn_outer_item::FnOuterItem, FormulaFnTypeLowering};

pub fn expand_predicate(attr: TokenStream, item: TokenStream) -> TokenStream {
    let attr = TokenStream2::from(attr);
    let form = match attr.to_string().as_str() {
        "" => PredicateForm::Defined,
        "derived" => PredicateForm::Derived,
        "inline" => PredicateForm::Inline,
        _ => {
            return syn::Error::new_spanned(attr, "expected `derived`, `inline` or no argument")
                .to_compile_error()
                .into()
        }
    };
    if form == PredicateForm::Inline {
        // On an error the predicate is still declared, as one without `inline`, so that its
        // calls type-check and the error is the only one reported.
        let func = match syn::parse::<FnItemWithSignature>(item.clone()) {
            Ok(func) => func,
            Err(e) => return e.to_compile_error().into(),
        };
        if let Some(message) = inline_predicate_error(&func) {
            let err = syn::Error::new_spanned(&func.sig().ident, message).to_compile_error();
            let predicate = TokenStream2::from(expand_spec_fn(
                item,
                SpecFnKind::Predicate,
                PredicateForm::Defined,
            ));
            return quote! { #err #predicate }.into();
        }
    }
    expand_spec_fn(item, SpecFnKind::Predicate, form)
}

/// Like a predicate, but the return type is any model type: the function is callable in the
/// term position of a specification.
pub fn expand_logic(attr: TokenStream, item: TokenStream) -> TokenStream {
    let attr = TokenStream2::from(attr);
    if !attr.is_empty() {
        let err = syn::Error::new_spanned(
            attr,
            "`logic` takes no argument; a formula expanded where it is called is a \
             `#[thrust_macros::predicate(inline)]`",
        )
        .to_compile_error();
        let logic = TokenStream2::from(expand_spec_fn(
            item,
            SpecFnKind::Logic,
            PredicateForm::Defined,
        ));
        return quote! { #err #logic }.into();
    }
    expand_spec_fn(item, SpecFnKind::Logic, PredicateForm::Defined)
}

/// `#[variant(e)]` written above `#[logic]` or `#[lemma]` is moved below it, where that attribute
/// takes it.
pub fn expand_variant(attr: TokenStream, item: TokenStream) -> TokenStream {
    let attr = TokenStream2::from(attr);
    let mut func = parse_macro_input!(item as FnItemWithSignature);
    let attrs = func.attrs_mut();
    let Some(logic) = attrs
        .iter()
        .position(|a| has_last_segment(a, "logic") || has_last_segment(a, "lemma"))
    else {
        let err = syn::Error::new(
            proc_macro2::Span::call_site(),
            "#[thrust_macros::variant] applies only to a logic function or a lemma",
        )
        .to_compile_error();
        return quote! { #err #func }.into();
    };
    attrs.insert(
        logic + 1,
        syn::parse_quote!(#[::thrust_macros::variant(#attr)]),
    );
    func.into_token_stream().into()
}

#[derive(PartialEq)]
enum SpecFnKind {
    Predicate,
    Logic,
}

/// The argument of `#[thrust_macros::predicate(..)]`.
#[derive(Clone, Copy, PartialEq)]
enum PredicateForm {
    /// No argument: the predicate is defined by its body.
    Defined,
    /// `derived`: a trait predicate an impl may leave undefined.
    Derived,
    /// `inline`: each call in a formula stands for the body at the call's arguments.
    Inline,
}

pub(crate) fn has_last_segment(attr: &syn::Attribute, name: &str) -> bool {
    attr.path()
        .segments
        .last()
        .is_some_and(|segment| segment.ident == name)
}

/// The lint levels of `attrs` that reach the generated companions of the item they are written
/// on, which stand next to it rather than inside it: each `allow`, `warn`, `deny`, `forbid` or
/// `expect` of a `thrust::` lint, an `expect` as `allow` (one `expect` copied to every companion
/// would go unfulfilled in all but one). The levels of rustc's own lints stay on the item: the
/// companions set some of those themselves (`unused_variables`), which a copied `forbid` would
/// contradict.
pub(crate) fn companion_lint_levels(attrs: &[syn::Attribute]) -> Vec<syn::Attribute> {
    attrs
        .iter()
        .filter_map(|attr| thrust_lint_level(attr, true))
        .collect()
}

/// The lint levels of `attrs` that a predicate or logic function, which the item it is written
/// on is replaced by, keeps: those of `thrust::` lints, as written. The levels of rustc's lints
/// are not kept, since the generated item sets some of those itself (`dead_code`), which a
/// `forbid` would contradict.
fn item_lint_levels(attrs: &[syn::Attribute]) -> Vec<syn::Attribute> {
    attrs
        .iter()
        .filter_map(|attr| thrust_lint_level(attr, false))
        .collect()
}

/// `attr` cut to its `thrust::` lints, if it is a lint level that names one; with
/// `expect_as_allow`, an `expect` becomes an `allow`.
fn thrust_lint_level(attr: &syn::Attribute, expect_as_allow: bool) -> Option<syn::Attribute> {
    let level = attr.path().get_ident()?.to_string();
    let level = match level.as_str() {
        "expect" if expect_as_allow => format_ident!("allow"),
        "allow" | "expect" | "warn" | "deny" | "forbid" => format_ident!("{}", level),
        _ => return None,
    };
    let metas = attr
        .parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
        .ok()?;
    let lints: Vec<&syn::Meta> = metas
        .iter()
        .filter(|meta| {
            matches!(meta, syn::Meta::Path(path)
                if path.segments.len() == 2 && path.segments[0].ident == "thrust")
        })
        .collect();
    if lints.is_empty() {
        return None;
    }
    Some(syn::parse_quote!(#[#level(#(#lints),*)]))
}

/// Removes the `#[thrust_macros::variant(e)]` attribute from `attrs`, returning `e`.
pub(crate) fn take_variant(attrs: &mut Vec<syn::Attribute>) -> syn::Result<Option<TokenStream2>> {
    let mut variants = attrs.iter().filter(|a| has_last_segment(a, "variant"));
    let variant = variants.next().map(|a| a.parse_args()).transpose()?;
    if let Some(extra) = variants.next() {
        return Err(syn::Error::new_spanned(
            extra,
            "a logic function takes one variant",
        ));
    }
    attrs.retain(|a| !has_last_segment(a, "variant"));
    Ok(variant)
}

/// Why `func` cannot be an inline predicate, if it cannot: its body is expanded at each call,
/// so it needs a Rust body.
fn inline_predicate_error(func: &FnItemWithSignature) -> Option<&'static str> {
    let Some(block) = func.block() else {
        return Some("an inline predicate needs a body");
    };
    if is_raw_smt2_body(block) {
        return Some("an inline predicate's body is a Rust expression, not SMT-LIB2");
    }
    if func.attrs().iter().any(is_thrust_opaque) {
        return Some(
            "an inline predicate cannot be `#[thrust::opaque]`: its calls are replaced by its body",
        );
    }
    None
}

/// Whether `attr` is `#[thrust::opaque]`.
fn is_thrust_opaque(attr: &syn::Attribute) -> bool {
    let segments: Vec<String> = attr
        .path()
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    segments == ["thrust", "opaque"]
}

/// `derived` marks a trait predicate declared without a body as `#[thrust::derived]`, `inline`
/// marks a predicate as `#[thrust::inline]`.
fn expand_spec_fn(item: TokenStream, kind: SpecFnKind, form: PredicateForm) -> TokenStream {
    let mut func = parse_macro_input!(item as FnItemWithSignature);
    let derived = form == PredicateForm::Derived;
    if derived && func.block().is_some() {
        let err = syn::Error::new_spanned(
            &func.sig().ident,
            "a derived predicate is declared in a trait without a body",
        )
        .to_compile_error();
        return quote! { #err #func }.into();
    }
    let marker = match (&kind, form) {
        (SpecFnKind::Predicate, PredicateForm::Defined) => quote!(#[thrust::predicate]),
        (SpecFnKind::Predicate, PredicateForm::Derived) => {
            quote!(#[thrust::predicate] #[thrust::derived])
        }
        (SpecFnKind::Predicate, PredicateForm::Inline) => {
            quote!(#[thrust::predicate] #[thrust::inline])
        }
        (SpecFnKind::Logic, _) => quote!(#[thrust::logic]),
    };
    let variant = match take_variant(func.attrs_mut()) {
        Ok(Some(_)) if kind != SpecFnKind::Logic => {
            let err = syn::Error::new_spanned(
                &func.sig().ident,
                "#[thrust_macros::variant] applies only to a #[thrust_macros::logic] function",
            )
            .to_compile_error();
            return quote! { #err #func }.into();
        }
        Ok(variant) => variant,
        Err(e) => {
            let err = e.to_compile_error();
            return quote! { #err #func }.into();
        }
    };
    let impl_trait_names = apit::take_names(func.attrs_mut());
    // `#[thrust::opaque]` is read by Thrust on the item this expands to.
    let opaque: Vec<syn::Attribute> = func
        .attrs_mut()
        .iter()
        .filter(|a| is_thrust_opaque(a))
        .cloned()
        .collect();
    let lint_levels = item_lint_levels(func.attrs());
    let companion_lint_levels = companion_lint_levels(func.attrs());
    let outer_context = match extract_outer_context(&func) {
        Ok(ctx) => ctx,
        Err(e) => {
            let err = e.to_compile_error();
            return quote! { #err #func }.into();
        }
    };

    let name = &func.sig().ident;
    let sig = apit::desugar_signature(func.sig(), &impl_trait_names);
    let def_generics = generic_params_tokens(&sig.generics);
    let turbofish = generic_turbofish(&sig.generics);
    let type_lowering = if let Some(outer_context) = &outer_context {
        FormulaFnTypeLowering::with_outer_context(&sig, outer_context)
    } else {
        FormulaFnTypeLowering::new(&sig)
    };
    let model_ty_params = type_lowering.lower_params(&sig.inputs);
    let model_ret = type_lowering.lower_return_type(&sig.output);

    let model_preds = type_lowering.model_where_predicates();
    let extended_where = extended_where_clause(&func, &model_preds);

    // A predicate body written as a Rust expression is translated through the
    // `formula_fn` pipeline; a raw SMT-LIB2 string-literal body is not.
    let is_rust_body = func.block().is_some_and(|block| !is_raw_smt2_body(block));
    let formula_fn_attr = if is_rust_body {
        quote! {
            #[thrust::formula_fn]
        }
    } else {
        quote!()
    };

    let vis = func.vis();
    // A `default` item of a specializable impl stays `default`.
    let defaultness = match &func {
        FnItemWithSignature::ItemFn(item_fn) => item_fn.modifiers.defaultness,
        FnItemWithSignature::ImplItemFn(impl_item_fn) => impl_item_fn.modifiers.defaultness,
        FnItemWithSignature::TraitItemFn(_) => None,
    };
    let sig = quote! {
        #(#lint_levels)*
        #[allow(dead_code)]
        #formula_fn_attr
        #marker
        #(#opaque)*
        #vis #defaultness fn #name #def_generics(#model_ty_params) -> #model_ret #extended_where
    };
    let mut block = match func.block() {
        Some(block) => block.clone(),
        // The default body lets an impl leave a derived predicate out. Thrust reads the
        // `#[thrust::derived]` marker instead and never analyzes this body.
        None if derived => syn::parse_quote!({ true }),
        None => return quote! { #sig; }.into(),
    };
    // The receiver `self` is lowered to a named `self_` parameter, so rewrite
    // references in the (Rust) body to match.
    if is_rust_body {
        rewrite_self_in_block(&mut block);
        crate::formula::rewrite_eq_in_block(&mut block);
    }
    if is_rust_body && kind == SpecFnKind::Logic {
        wrap_result_literals_in_block(&mut block);
    }
    let Some(mut variant) = variant else {
        return quote! { #sig #block }.into();
    };
    if func.sig().receiver().is_some() {
        variant = variant
            .into_iter()
            .map(|tt| rewrite_self_in_tokens(tt, &format_ident!("self_")))
            .collect();
    }
    let variant = crate::formula::expand(variant);
    let variant_name = format_ident!("_thrust_variant_{}", name);
    let path_prefix = outer_context.as_ref().map(|_| quote!(Self::));
    quote! {
        #[allow(path_statements)]
        #sig {
            #[thrust::variant_path]
            #path_prefix #variant_name #turbofish;
            #block
        }

        #(#companion_lint_levels)*
        #[allow(dead_code, unused_variables, non_snake_case)]
        #[thrust::formula_fn]
        #[thrust::logic]
        fn #variant_name #def_generics(#model_ty_params)
            -> impl crate::thrust_models::Model<Ty: crate::thrust_models::model::Integer>
            #extended_where
        {
            #variant
        }
    }
    .into()
}

/// Writes each unsuffixed integer literal that a logic function's body returns as
/// `int_lit(n)`, which takes the model of the result type where a bare literal is an `i32`.
fn wrap_result_literals(expr: &mut syn::Expr) {
    match expr {
        syn::Expr::If(e) => {
            wrap_result_literals_in_block(&mut e.then_branch);
            if let Some((_, else_branch)) = &mut e.else_branch {
                wrap_result_literals(else_branch);
            }
        }
        syn::Expr::Match(e) => {
            for arm in &mut e.arms {
                wrap_result_literals(&mut arm.body);
            }
        }
        syn::Expr::Block(e) => wrap_result_literals_in_block(&mut e.block),
        syn::Expr::Paren(e) => wrap_result_literals(&mut e.expr),
        _ if is_unsuffixed_int_literal(expr) => {
            *expr = syn::parse_quote!(crate::thrust_models::model::int_lit(#expr));
        }
        _ => {}
    }
}

fn wrap_result_literals_in_block(block: &mut syn::Block) {
    if let Some(syn::Stmt::Expr(expr, None)) = block.stmts.last_mut() {
        wrap_result_literals(expr);
    }
}

fn is_unsuffixed_int_literal(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Int(lit),
            ..
        }) => lit.suffix().is_empty(),
        syn::Expr::Unary(syn::ExprUnary {
            op: syn::UnOp::Neg(_),
            expr,
            ..
        }) => is_unsuffixed_int_literal(expr),
        _ => false,
    }
}

/// Whether a predicate body is a raw SMT-LIB2 definition, i.e. it contains a
/// string-literal statement such as `"(= ..)"; true`.
fn is_raw_smt2_body(block: &syn::Block) -> bool {
    block.stmts.iter().any(|stmt| {
        matches!(
            stmt,
            syn::Stmt::Expr(
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(_),
                    ..
                }),
                _,
            )
        )
    })
}

pub fn expand_law(item: TokenStream) -> TokenStream {
    let mut func = parse_macro_input!(item as FnItemWithSignature);
    func.attrs_mut().push(syn::parse_quote!(#[thrust::law]));
    // A law is a statement the program does not call.
    func.attrs_mut()
        .push(syn::parse_quote!(#[allow(dead_code)]));
    // A law proved by its contract alone, with an empty or no body, reads none of its parameters.
    let proved_by_contract = func.block().is_none_or(|block| block.stmts.is_empty());
    let attrs = func.attrs_mut().clone();
    allow_unused_contract_params(&attrs, &mut func.sig_mut().inputs, proved_by_contract);
    func.into_token_stream().into()
}

/// Whether `attr` is one of the specification attributes whose tokens name the parameters a
/// contract reads.
fn is_contract_attr(attr: &syn::Attribute) -> bool {
    let Some(last) = attr.path().segments.last() else {
        return false;
    };
    let name = last.ident.to_string();
    has_role(&name, Role::ClauseAttr) || name == "variant"
}

/// The identifiers `tokens` mention, for an argument that does not parse as formulas.
fn idents_in(tokens: proc_macro2::TokenStream, out: &mut std::collections::HashSet<String>) {
    for token in tokens {
        match token {
            proc_macro2::TokenTree::Ident(ident) => {
                out.insert(ident.to_string());
            }
            proc_macro2::TokenTree::Group(group) => idents_in(group.stream(), out),
            _ => {}
        }
    }
}

/// The variables formulas read that no closure among them binds (`forall(|n| ..)`).
#[derive(Default)]
struct Mentions {
    bound: Vec<std::collections::HashSet<String>>,
    found: std::collections::HashSet<String>,
}

impl<'ast> syn::visit::Visit<'ast> for Mentions {
    fn visit_expr_closure(&mut self, closure: &'ast syn::ExprClosure) {
        #[derive(Default)]
        struct Binders(std::collections::HashSet<String>);
        impl<'ast> syn::visit::Visit<'ast> for Binders {
            fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
                self.0.insert(pat.ident.to_string());
            }
        }
        let mut binders = Binders::default();
        for input in &closure.inputs {
            syn::visit::Visit::visit_pat(&mut binders, input);
        }
        self.bound.push(binders.0);
        syn::visit::Visit::visit_expr(self, &closure.body);
        self.bound.pop();
    }

    // A formula macro (`pre!(f(x))`, `post!(f(x), y)`) reads its arguments; the visitor does not
    // look into a macro's tokens by itself.
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        use syn::parse::Parser as _;
        let parser = Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated;
        match parser.parse2(mac.tokens.clone()) {
            Ok(args) => {
                for arg in &args {
                    syn::visit::Visit::visit_expr(self, arg);
                }
            }
            Err(_) => idents_in(mac.tokens.clone(), &mut self.found),
        }
    }

    fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
        if let Some(ident) = path.path.get_ident() {
            let name = ident.to_string();
            if self.bound.iter().all(|scope| !scope.contains(&name)) {
                self.found.insert(name);
            }
        }
        syn::visit::visit_expr_path(self, path);
    }
}

/// The variables the arguments of contract attribute `attr` read: its formulas (after the
/// `==>` of the formula syntax is read), those inside formula macros (`pre!`) included, or,
/// where the formula syntax cannot read them or they do not parse, every identifier.
fn mentioned_by(attr: &syn::Attribute, out: &mut std::collections::HashSet<String>) {
    use syn::parse::Parser as _;
    let Ok(list) = attr.meta.require_list() else {
        return;
    };
    let tokens = list.tokens.clone();
    let parser = Punctuated::<syn::Expr, syn::Token![,]>::parse_separated_nonempty;
    let raw = attr
        .path()
        .segments
        .last()
        .is_some_and(|s| s.ident != "_requires_ensures");
    let expanded = if raw {
        crate::formula::expand(tokens.clone())
    } else {
        tokens.clone()
    };
    // `formula::expand` reports an argument it cannot read as a `compile_error!`.
    let failed = |exprs: &Punctuated<syn::Expr, syn::Token![,]>| {
        exprs.iter().any(|e| {
            matches!(e, syn::Expr::Macro(m) if m.mac.path.is_ident("compile_error")
                || m.mac.path.segments.last().is_some_and(|s| s.ident == "compile_error"))
        })
    };
    let exprs = match parser.parse2(expanded) {
        Ok(exprs) if !failed(&exprs) => exprs,
        _ => return idents_in(tokens, out),
    };
    let mut mentions = Mentions::default();
    for expr in &exprs {
        syn::visit::Visit::visit_expr(&mut mentions, expr);
    }
    out.extend(mentions.found);
}

/// Allows `unused_variables` on each parameter of `inputs` the contract attributes among `attrs`
/// mention, which the contract reads although the body may not, or on every parameter when
/// `all`; the other parameters keep their warning.
pub fn allow_unused_contract_params(
    attrs: &[syn::Attribute],
    inputs: &mut syn::punctuated::Punctuated<syn::FnArg, syn::Token![,]>,
    all: bool,
) {
    let mut mentioned = std::collections::HashSet::new();
    for attr in attrs.iter().filter(|a| is_contract_attr(a)) {
        mentioned_by(attr, &mut mentioned);
    }
    for input in inputs.iter_mut() {
        let syn::FnArg::Typed(param) = input else {
            continue;
        };
        let syn::Pat::Ident(pat) = &*param.pat else {
            continue;
        };
        if all || mentioned.contains(&pat.ident.to_string()) {
            param
                .attrs
                .push(syn::parse_quote!(#[allow(unused_variables)]));
        }
    }
}

pub fn expand_requires(attr: TokenStream, item: TokenStream) -> TokenStream {
    let expr = crate::formula::expand(attr.into());
    let mut func = parse_macro_input!(item as FnItemWithSignature);

    let (req_expr, ens_expr) = match extract_requires_ensures(&mut func) {
        Ok((req, ens)) => (req, ens),
        Err(e) => return e.to_compile_error().into(),
    };
    func.attrs_mut().push(syn::parse_quote!(
        #[::thrust_macros::_requires_ensures((#req_expr) && (#expr), #ens_expr)]
    ));

    func.into_token_stream().into()
}

pub fn expand_ensures(attr: TokenStream, item: TokenStream) -> TokenStream {
    let expr = crate::formula::expand(attr.into());
    let mut func = parse_macro_input!(item as FnItemWithSignature);

    let (req_expr, ens_expr) = match extract_requires_ensures(&mut func) {
        Ok((req, ens)) => (req, ens),
        Err(e) => return e.to_compile_error().into(),
    };
    func.attrs_mut().push(syn::parse_quote!(
        #[::thrust_macros::_requires_ensures(#req_expr, (#ens_expr) && (#expr))]
    ));

    func.into_token_stream().into()
}

pub fn expand_requires_ensures(attr: TokenStream, item: TokenStream) -> TokenStream {
    use syn::parse::Parser as _;
    let parser = Punctuated::<syn::Expr, syn::Token![,]>::parse_separated_nonempty;
    let mut exprs = match parser.parse(attr.clone()) {
        Ok(exprs) => exprs,
        Err(e) => return e.to_compile_error().into(),
    };
    if exprs.len() != 2 {
        return syn::Error::new_spanned(
            TokenStream2::from(attr),
            "expected exactly two comma-separated expressions in _requires_ensures attribute",
        )
        .to_compile_error()
        .into();
    }

    let ens_expr = exprs.pop().unwrap();
    let req_expr = exprs.pop().unwrap();

    let func = parse_macro_input!(item as FnItemWithSignature);
    let outer_context = match extract_outer_context(&func) {
        Ok(ctx) => ctx,
        Err(e) => {
            let err = e.to_compile_error();
            return quote! { #err #func }.into();
        }
    };
    let mut tokens = ExpandedTokens::new(func, req_expr, ens_expr);
    if let Some(ctx) = outer_context {
        tokens = tokens.with_outer_context(ctx);
    }
    tokens.into_token_stream().into()
}

#[allow(clippy::enum_variant_names)]
#[derive(Debug, Clone)]
pub enum FnItemWithSignature {
    ItemFn(syn::ItemFn),
    ImplItemFn(syn::ImplItemFn),
    TraitItemFn(syn::TraitItemFn),
}

impl syn::parse::Parse for FnItemWithSignature {
    fn parse(input: syn::parse::ParseStream) -> syn::Result<Self> {
        use syn::parse::discouraged::Speculative as _;

        let fork = input.fork();
        if let Ok(item_fn) = fork.parse::<syn::ItemFn>() {
            input.advance_to(&fork);
            return Ok(Self::ItemFn(item_fn));
        }

        let fork = input.fork();
        if let Ok(impl_item_fn) = fork.parse::<syn::ImplItemFn>() {
            input.advance_to(&fork);
            return Ok(Self::ImplItemFn(impl_item_fn));
        }

        let fork = input.fork();
        if let Ok(trait_item_fn) = fork.parse::<syn::TraitItemFn>() {
            input.advance_to(&fork);
            return Ok(Self::TraitItemFn(trait_item_fn));
        }

        Err(input.error("expected a free function, an impl method, or a trait method"))
    }
}

impl quote::ToTokens for FnItemWithSignature {
    fn to_tokens(&self, tokens: &mut TokenStream2) {
        match self {
            FnItemWithSignature::ItemFn(item_fn) => item_fn.to_tokens(tokens),
            FnItemWithSignature::ImplItemFn(impl_item_fn) => impl_item_fn.to_tokens(tokens),
            FnItemWithSignature::TraitItemFn(trait_item_fn) => trait_item_fn.to_tokens(tokens),
        }
    }
}

impl FnItemWithSignature {
    pub fn block(&self) -> Option<&syn::Block> {
        match self {
            FnItemWithSignature::ItemFn(item_fn) => Some(&item_fn.block),
            FnItemWithSignature::ImplItemFn(impl_item_fn) => Some(&impl_item_fn.block),
            FnItemWithSignature::TraitItemFn(_) => None,
        }
    }

    pub fn block_mut(&mut self) -> Option<&mut syn::Block> {
        match self {
            FnItemWithSignature::ItemFn(item_fn) => Some(&mut item_fn.block),
            FnItemWithSignature::ImplItemFn(impl_item_fn) => Some(&mut impl_item_fn.block),
            FnItemWithSignature::TraitItemFn(_) => None,
        }
    }

    pub fn vis(&self) -> Option<&syn::Visibility> {
        match self {
            FnItemWithSignature::ItemFn(item_fn) => Some(&item_fn.vis),
            FnItemWithSignature::ImplItemFn(impl_item_fn) => Some(&impl_item_fn.vis),
            FnItemWithSignature::TraitItemFn(_) => None,
        }
    }

    pub fn attrs(&self) -> &[syn::Attribute] {
        match self {
            FnItemWithSignature::ItemFn(item_fn) => &item_fn.attrs,
            FnItemWithSignature::ImplItemFn(impl_item_fn) => &impl_item_fn.attrs,
            FnItemWithSignature::TraitItemFn(trait_item_fn) => &trait_item_fn.attrs,
        }
    }

    pub fn attrs_mut(&mut self) -> &mut Vec<syn::Attribute> {
        match self {
            FnItemWithSignature::ItemFn(item_fn) => &mut item_fn.attrs,
            FnItemWithSignature::ImplItemFn(impl_item_fn) => &mut impl_item_fn.attrs,
            FnItemWithSignature::TraitItemFn(trait_item_fn) => &mut trait_item_fn.attrs,
        }
    }

    pub fn sig(&self) -> &syn::Signature {
        match self {
            FnItemWithSignature::ItemFn(item_fn) => &item_fn.sig,
            FnItemWithSignature::ImplItemFn(impl_item_fn) => &impl_item_fn.sig,
            FnItemWithSignature::TraitItemFn(trait_item_fn) => &trait_item_fn.sig,
        }
    }

    pub fn sig_mut(&mut self) -> &mut syn::Signature {
        match self {
            FnItemWithSignature::ItemFn(item_fn) => &mut item_fn.sig,
            FnItemWithSignature::ImplItemFn(impl_item_fn) => &mut impl_item_fn.sig,
            FnItemWithSignature::TraitItemFn(trait_item_fn) => &mut trait_item_fn.sig,
        }
    }
}

fn extract_requires_ensures(func: &mut FnItemWithSignature) -> syn::Result<(syn::Expr, syn::Expr)> {
    let mut result = None;

    let requires_ensures_path: syn::Path = syn::parse_quote!(::thrust_macros::_requires_ensures);

    for attr in func.attrs() {
        if attr.path() == &requires_ensures_path {
            if result.is_some() {
                return Err(syn::Error::new_spanned(
                    attr,
                    "multiple _requires_ensures attributes found; expected at most one",
                ));
            }

            let parser = Punctuated::<syn::Expr, syn::Token![,]>::parse_separated_nonempty;
            let mut exprs = attr.parse_args_with(parser)?;
            if exprs.len() != 2 {
                return Err(syn::Error::new_spanned(
                    attr,
                    "expected exactly two comma-separated expressions in _requires_ensures attribute",
                ));
            }
            let ens_expr = exprs.pop().unwrap();
            let req_expr = exprs.pop().unwrap();
            result = Some((req_expr, ens_expr));
        }
    }

    func.attrs_mut()
        .retain(|attr| attr.path() != &requires_ensures_path);

    if let Some((req_expr, ens_expr)) = result {
        Ok((req_expr, ens_expr))
    } else {
        Ok((syn::parse_quote!(true), syn::parse_quote!(true)))
    }
}

fn extract_outer_context(func: &FnItemWithSignature) -> syn::Result<Option<FnOuterItem>> {
    let outer_context = crate::extract_outer_context(func.attrs())?;
    if mentions_self(func.sig()) && outer_context.is_none() {
        return Err(syn::Error::new_spanned(
            func.sig().ident.clone(),
            "Wrap the surrounding impl block or trait definition with #[thrust_macros::context] to annotate methods",
        ));
    }
    Ok(outer_context)
}

struct ExpandedTokens {
    func: FnItemWithSignature,
    /// `func`'s signature with argument-position `impl Trait` desugared into named
    /// generic parameters (see [`mod@crate::apit`]); the source of every generated
    /// companion's parameters and generics. Equal to `func`'s own signature unless it
    /// has such a parameter.
    sig: syn::Signature,

    requires_name: syn::Ident,
    ensures_name: syn::Ident,
    req_expr: syn::Expr,
    ens_expr: syn::Expr,

    def_generics: TokenStream2,
    /// Turbofish instantiating a companion, over `sig`'s generics.
    turbofish: TokenStream2,
    /// Turbofish for the call to the annotated function itself: empty when it takes an
    /// argument-position `impl Trait`, since rustc rejects explicit generic arguments
    /// for such a function and infers them from the call's arguments instead.
    target_turbofish: TokenStream2,

    outer_context: Option<FnOuterItem>,
}

impl quote::ToTokens for ExpandedTokens {
    fn to_tokens(&self, tokens: &mut TokenStream2) {
        if self.is_extern_spec_fn() {
            self.expand_extern_spec_fn().to_tokens(tokens);
        } else {
            self.expand().to_tokens(tokens);
        }
    }
}

impl ExpandedTokens {
    fn new(
        mut func: FnItemWithSignature,
        mut req_expr: syn::Expr,
        mut ens_expr: syn::Expr,
    ) -> Self {
        let impl_trait_names = apit::take_names(func.attrs_mut());
        let name = &func.sig().ident;
        let requires_name = format_ident!("_thrust_requires_{}", name);
        let ensures_name = format_ident!("_thrust_ensures_{}", name);

        let sig = apit::desugar_signature(func.sig(), &impl_trait_names);
        let def_generics = generic_params_tokens(&sig.generics);
        let turbofish = generic_turbofish(&sig.generics);
        let target_turbofish = if apit::count_arg_position_impl_traits(func.sig()) > 0 {
            quote!()
        } else {
            turbofish.clone()
        };

        if func.sig().receiver().is_some() {
            rewrite_self_in_expr(&mut req_expr);
            rewrite_self_in_expr(&mut ens_expr);
        }

        Self {
            func,
            sig,
            req_expr,
            ens_expr,
            requires_name,
            ensures_name,
            def_generics,
            turbofish,
            target_turbofish,
            outer_context: None,
        }
    }

    fn with_outer_context(mut self, outer_item: FnOuterItem) -> Self {
        self.outer_context = Some(outer_item);
        self
    }

    fn type_lowering(&self) -> FormulaFnTypeLowering<'_> {
        if let Some(outer_context) = &self.outer_context {
            FormulaFnTypeLowering::with_outer_context(&self.sig, outer_context)
        } else {
            FormulaFnTypeLowering::new(&self.sig)
        }
    }

    /// The companions' where clause: the function's own predicates and the `Model` bounds of its
    /// types. In a trait, `Self: Sized` keeps the companions, which take no `self`, out of the
    /// vtable, so that a trait with contracts stays dyn compatible.
    fn extended_where_clause(&self) -> TokenStream2 {
        let mut preds = self.type_lowering().model_where_predicates();
        if matches!(self.outer_context, Some(FnOuterItem::ItemTrait(_))) {
            preds.push(syn::parse_quote!(Self: ::core::marker::Sized));
        }
        extended_where_clause(&self.func, &preds)
    }

    fn is_extern_spec_fn(&self) -> bool {
        let extern_spec_fn_path: syn::Path = syn::parse_quote!(thrust::extern_spec_fn);
        self.func
            .attrs()
            .iter()
            .any(|a| a.path() == &extern_spec_fn_path)
    }

    fn requires_fn(&self) -> TokenStream2 {
        let requires_name = &self.requires_name;
        let def_generics = &self.def_generics;
        let model_ty_params = self.type_lowering().lower_params(&self.sig.inputs);
        let extended_where = self.extended_where_clause();
        let req_expr = &self.req_expr;
        let lint_levels = companion_lint_levels(self.func.attrs());

        quote! {
            #(#lint_levels)*
            #[allow(unused_variables)]
            #[allow(non_snake_case)]
            #[thrust::formula_fn]
            fn #requires_name #def_generics(#model_ty_params) -> bool #extended_where {
                #req_expr
            }
        }
    }

    fn ensures_fn(&self) -> TokenStream2 {
        let ensures_name = &self.ensures_name;
        let def_generics = &self.def_generics;
        let model_ty_params = &self.type_lowering().lower_params(&self.sig.inputs);
        let extended_where = self.extended_where_clause();
        let ret_model_ty = &self.type_lowering().lower_return_type(&self.sig.output);
        let ens_expr = &self.ens_expr;
        let lint_levels = companion_lint_levels(self.func.attrs());

        quote! {
            #(#lint_levels)*
            #[allow(unused_variables)]
            #[allow(non_snake_case)]
            #[thrust::formula_fn]
            fn #ensures_name #def_generics(result: #ret_model_ty, #model_ty_params) -> bool #extended_where {
                #ens_expr
            }
        }
    }

    fn path_prefix(&self) -> Option<TokenStream2> {
        self.outer_context.as_ref()?;
        Some(quote!(Self::))
    }

    fn expand(&self) -> TokenStream2 {
        let func = self.func.clone();
        let requires_fn = self.requires_fn();
        let ensures_fn = self.ensures_fn();

        let extern_spec_name = format_ident!("_thrust_extern_spec_{}", self.func.sig().ident);
        let def_generics = &self.def_generics;
        let orig_output = &self.func.sig().output;
        let extended_where = self.extended_where_clause();

        let requires_name = &self.requires_name;
        let ensures_name = &self.ensures_name;
        let turbofish = &self.turbofish;
        let path_prefix = self.path_prefix();

        let name = &self.func.sig().ident;
        let target_turbofish = &self.target_turbofish;
        let (extern_spec_inputs, call_args) = rewrite_inputs_for_call(&self.sig.inputs);

        quote! {
            #func

            #requires_fn
            #ensures_fn

            #[thrust::extern_spec_fn]
            #[allow(path_statements, non_snake_case)]
            fn #extern_spec_name #def_generics(#extern_spec_inputs) #orig_output #extended_where {
                #[thrust::requires_path]
                #path_prefix #requires_name #turbofish;

                #[thrust::ensures_path]
                #path_prefix #ensures_name #turbofish;

                #path_prefix #name #target_turbofish(#call_args)
            }
        }
    }

    fn expand_extern_spec_fn(&self) -> TokenStream2 {
        let requires_name = &self.requires_name;
        let ensures_name = &self.ensures_name;
        let turbofish = &self.turbofish;
        let path_prefix = self.path_prefix();

        let mut func = self.func.clone();
        // The marker statements below turbofish the companions with the fresh
        // `impl Trait` parameters, which only a desugared signature can name.
        *func.sig_mut() = self.sig.clone();
        let func_tokens = if let Some(block) = func.block_mut() {
            let orig_stmts = block.stmts.drain(..).collect::<Vec<_>>();
            *block = syn::parse_quote!({
                #[thrust::requires_path]
                #path_prefix #requires_name #turbofish;

                #[thrust::ensures_path]
                #path_prefix #ensures_name #turbofish;

                #(#orig_stmts)*
            });
            quote! {
                #[allow(path_statements)]
                #func
            }
        } else {
            let error = syn::Error::new_spanned(
                func.sig().ident.clone(),
                "extern_spec_fn must have a function body",
            )
            .into_compile_error();
            quote! {
                #error
                #func
            }
        };

        let requires_fn = self.requires_fn();
        let ensures_fn = self.ensures_fn();

        quote! {
            #requires_fn
            #ensures_fn

            #func_tokens
        }
    }
}

fn mentions_self(sig: &syn::Signature) -> bool {
    struct Visitor {
        mentions_self: bool,
    }

    impl syn::visit::Visit<'_> for Visitor {
        fn visit_ident(&mut self, i: &syn::Ident) {
            if i == "self" || i == "Self" {
                self.mentions_self = true;
            }
        }
    }

    let mut visitor = Visitor {
        mentions_self: false,
    };
    use syn::visit::Visit as _;
    visitor.visit_signature(sig);
    visitor.mentions_self
}

struct RewriteSelf;

impl syn::visit_mut::VisitMut for RewriteSelf {
    fn visit_ident_mut(&mut self, ident: &mut syn::Ident) {
        if ident == "self" {
            *ident = format_ident!("self_");
        }
    }

    // syn skips macro token streams, so rewrite `self` inside the
    // `formula!(..)` wrapper by hand.
    fn visit_macro_mut(&mut self, mac: &mut syn::Macro) {
        let self_ = format_ident!("self_");
        mac.tokens = std::mem::take(&mut mac.tokens)
            .into_iter()
            .map(|tt| rewrite_self_in_tokens(tt, &self_))
            .collect();
    }
}

fn rewrite_self_in_expr(expr: &mut syn::Expr) {
    use syn::visit_mut::VisitMut as _;
    RewriteSelf.visit_expr_mut(expr);
}

fn rewrite_self_in_block(block: &mut syn::Block) {
    use syn::visit_mut::VisitMut as _;
    RewriteSelf.visit_block_mut(block);
}

/// Replaces a `self` identifier with `self_`, recursing into groups. Operates on
/// a single token tree so callers can `map` it over a stream.
pub fn rewrite_self_in_tokens(token: impl Into<TokenTree>, self_: &Ident) -> TokenTree {
    match token.into() {
        TokenTree::Ident(id) if id == "self" => TokenTree::Ident(self_.clone()),
        TokenTree::Group(g) => {
            let inner = g
                .stream()
                .into_iter()
                .map(|tt| rewrite_self_in_tokens(tt, self_))
                .collect();
            let mut new_group = Group::new(g.delimiter(), inner);
            new_group.set_span(g.span());
            TokenTree::Group(new_group)
        }
        other => other,
    }
}

/// Returns `<T: Bound, U, 'a>` — the generic param list for function definitions,
/// without a where clause.
pub fn generic_params_tokens(generics: &Generics) -> TokenStream2 {
    if generics.params.is_empty() {
        return quote!();
    }
    let params = &generics.params;
    quote!(<#params>)
}

/// Returns `::<T, U>` for turbofish use, or nothing if no generic params.
pub fn generic_turbofish(generics: &Generics) -> TokenStream2 {
    let args: Vec<TokenStream2> = generics
        .params
        .iter()
        .flat_map(|p| match p {
            GenericParam::Type(tp) => Some(tp.ident.to_token_stream()),
            GenericParam::Lifetime(_) => None,
            GenericParam::Const(cp) => Some(cp.ident.to_token_stream()),
        })
        .collect();
    if args.is_empty() {
        return quote!();
    }
    quote!(::<#(#args),*>)
}

/// For the extern_spec wrapper: replaces every typed parameter with a fresh `_arg_N` ident,
/// returning `(rewritten_inputs_tokens, call_args_tokens)`.
fn rewrite_inputs_for_call(
    inputs: &syn::punctuated::Punctuated<FnArg, syn::token::Comma>,
) -> (TokenStream2, TokenStream2) {
    let mut rewritten: Vec<TokenStream2> = Vec::new();
    let mut call_args: Vec<TokenStream2> = Vec::new();

    for (i, arg) in inputs.iter().enumerate() {
        match arg {
            FnArg::Typed(pt) => {
                let fresh = format_ident!("_arg_{}", i);
                let ty = &pt.ty;
                rewritten.push(quote!(#fresh: #ty));
                call_args.push(fresh.to_token_stream());
            }
            FnArg::Receiver(_) => {
                rewritten.push(arg.to_token_stream());
                call_args.push(quote!(self));
            }
        }
    }

    (quote!(#(#rewritten),*), quote!(#(#call_args),*))
}

/// Builds `where <original predicates>, <model predicates>`.
/// Returns an empty token stream when both sets are empty.
pub fn extended_where_clause(
    func: &FnItemWithSignature,
    model_preds: &Vec<syn::WherePredicate>,
) -> TokenStream2 {
    let existing: Vec<&WherePredicate> = func
        .sig()
        .generics
        .where_clause
        .as_ref()
        .map(|wc| wc.predicates.iter().collect())
        .unwrap_or_default();

    if existing.is_empty() && model_preds.is_empty() {
        return quote!();
    }

    quote! { where #(#existing,)* #(#model_preds),* }
}
