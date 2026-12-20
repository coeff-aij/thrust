//! Puts `#[thrust_macros::context]` on the items of a user's source file that need it, before
//! rustc parses the file, so that the user does not write the attribute.
//!
//! The rewrite is text insertion at the start of an item's first line, so line numbers do not move.
//! It runs as a rustc [`FileLoader`], hence on the crate root and on every out-of-line module file,
//! and never on the injected `std.rs`, which the driver parses from a string.
//!
//! An item needs the attribute when
//! - it is an `impl` or `trait` with a method carrying a specification attribute (the attribute
//!   stamps the enclosing header on its methods), or with a method that needs it;
//! - it is a function whose body has a `for` loop opening with `invariant!` or
//!   `partial_invariant!`, a `block_contract!` (in a generic function or a method, or with an
//!   attribute written on the call), or a specification macro whose tokens name a
//!   generic parameter of the function or of the enclosing `impl`/`trait`, or `Self`, or a
//!   `closure!` in a function with such generics that leaves a type of its closure to inference,
//!   whose clauses are typed in the function at types that may mention them (a closure with
//!   clause attributes counts as a `closure!`).
//!
//! A function with a specification and none of these is left alone: the attribute would only add
//! `Model` bounds to it.

use std::collections::BTreeSet;
use std::io;
use std::path::Path;
use std::sync::Arc;

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::spanned::Spanned;
use syn::visit::Visit;

// Which macros have their formulas rewritten against the host's generics, shared with the
// expander.
mod formula_macro_names {
    include!("../thrust-macros/src/formula_macro_names.rs");
}
use formula_macro_names::FORMULA_MACROS;
const LOOP_INVARIANT_MACROS: &[&str] = &["invariant", "partial_invariant"];
const HOISTED_MACROS: &[&str] = &["block_contract"];
// `clause_of_attribute`: which attributes make a closure expression a `closure!`, shared with the
// expander.
include!("../thrust-macros/src/closure_clauses.rs");
// Which variables a formula reads without a binder, shared with the expander.
mod formula_free_names {
    include!("../thrust-macros/src/formula_free_names.rs");
}
// Which paths are Thrust's `block_contract!` and which attributes on a call in another macro's
// arguments are lost, shared with the expander (which reports them).
mod block_attr_scan {
    include!("../thrust-macros/src/block_attr_scan.rs");
}
// Which attributes state a method's contract, shared with the expander.
mod clause_attr_names {
    include!("../thrust-macros/src/clause_attr_names.rs");
}
/// The attributes of a specification besides those that state a contract.
const ITEM_SPEC_ATTRS: &[&str] = &["law", "lemma", "predicate", "logic", "variant"];

/// Reads files as rustc does and rewrites the Rust sources.
pub struct ContextInjectingLoader;

impl rustc_span::source_map::FileLoader for ContextInjectingLoader {
    fn file_exists(&self, path: &Path) -> bool {
        path.exists()
    }

    fn read_file(&self, path: &Path) -> io::Result<String> {
        let text = std::fs::read_to_string(path)?;
        if path.extension().is_some_and(|ext| ext == "rs") {
            return Ok(inject(&text));
        }
        Ok(text)
    }

    fn read_binary_file(&self, path: &Path) -> io::Result<Arc<[u8]>> {
        Ok(std::fs::read(path)?.into())
    }
}

/// The source with the attribute put before each item that needs it.
pub fn inject(text: &str) -> String {
    let Ok(file) = syn::parse_file(text) else {
        return text.to_owned();
    };
    let mut starts = BTreeSet::new();
    for item in &file.items {
        visit_item(item, &mut starts);
    }
    insert_at(text, &starts)
}

/// Inserts the attribute for each item start (line, column), the last first so that the columns of
/// the earlier ones stay valid. Where the line before the item holds no comment, the attribute goes
/// at the end of that line, which moves no column of a diagnostic; otherwise (or on the first line)
/// it goes before the item, which moves the columns of the item's first line only.
fn insert_at(text: &str, starts: &BTreeSet<(usize, usize)>) -> String {
    let mut lines: Vec<String> = text.split_inclusive('\n').map(str::to_owned).collect();
    for &(line, column) in starts.iter().rev() {
        if line >= 2 && append_to_line(&mut lines[line - 2]) {
            continue;
        }
        let line = &mut lines[line - 1];
        let offset = line
            .char_indices()
            .nth(column)
            .map_or(line.len(), |(offset, _)| offset);
        line.insert_str(offset, ATTRIBUTE);
    }
    lines.concat()
}

macro_rules! injected_mark {
    () => {
        "/*thrust-injected*/"
    };
}

/// The text that marks an inserted attribute as the driver's, not the user's: the spec-style
/// lints skip it, and `scripts/apply_spec_style_fixes.py` subtracts it from the columns of the
/// diagnostics of its line.
pub const INJECTED_MARK: &str = injected_mark!();

/// The attribute inserted before an item, ending in a space.
const ATTRIBUTE: &str = concat!("#[thrust_macros::context", injected_mark!(), "] ");

/// Appends the attribute after the code of `line`, unless the line may hold a comment (or the end
/// of a block comment); returns whether it did.
fn append_to_line(line: &mut String) -> bool {
    if ["//", "/*", "*/"]
        .iter()
        .any(|marker| line.contains(marker))
    {
        return false;
    }
    let code_end = line.trim_end().len();
    line.insert_str(code_end, &format!(" {}", ATTRIBUTE.trim_end()));
    true
}

fn visit_item(item: &syn::Item, starts: &mut BTreeSet<(usize, usize)>) {
    match item {
        syn::Item::Mod(module) => {
            for item in module.content.iter().flat_map(|(_, items)| items) {
                visit_item(item, starts);
            }
        }
        syn::Item::Fn(func) => {
            let generics = generic_names(&func.sig.generics, &[]);
            if !has_context(&func.attrs)
                && needs_context(&func.attrs, &func.sig, &func.block, &generics)
            {
                starts.insert(start_of(&func.attrs, item));
            }
        }
        syn::Item::Impl(item_impl) => {
            let outer = generic_names(&item_impl.generics, &["Self"]);
            let methods = item_impl.items.iter().filter_map(|item| match item {
                syn::ImplItem::Fn(method) => {
                    Some((&method.attrs, &method.sig, Some(&method.block)))
                }
                _ => None,
            });
            if !has_context(&item_impl.attrs) && any_method_needs_context(methods, &outer) {
                starts.insert(start_of(&item_impl.attrs, item));
            }
        }
        syn::Item::Trait(item_trait) => {
            let outer = generic_names(&item_trait.generics, &["Self"]);
            let methods = item_trait.items.iter().filter_map(|item| match item {
                syn::TraitItem::Fn(method) => {
                    Some((&method.attrs, &method.sig, method.default.as_ref()))
                }
                _ => None,
            });
            if !has_context(&item_trait.attrs) && any_method_needs_context(methods, &outer) {
                starts.insert(start_of(&item_trait.attrs, item));
            }
        }
        _ => {}
    }
}

fn any_method_needs_context<'a>(
    mut methods: impl Iterator<
        Item = (
            &'a Vec<syn::Attribute>,
            &'a syn::Signature,
            Option<&'a syn::Block>,
        ),
    >,
    outer: &[String],
) -> bool {
    methods.any(|(attrs, sig, body)| {
        let generics = generic_names(&sig.generics, &[]);
        let names: Vec<String> = outer.iter().chain(&generics).cloned().collect();
        attrs.iter().any(is_spec_attr)
            || body.is_some_and(|body| needs_context(attrs, sig, body, &names))
    })
}

fn start_of(attrs: &[syn::Attribute], item: &syn::Item) -> (usize, usize) {
    let start = match attrs.first() {
        Some(attr) => attr.span().start(),
        None => item.span().start(),
    };
    (start.line, start.column)
}

/// Matches by the last segment only, like [`is_spec_attr`]: an attribute named `context` is taken
/// as Thrust's, and a missed injection or a doubled `context` is harmless.
fn has_context(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path()
            .segments
            .last()
            .is_some_and(|segment| segment.ident == "context")
    })
}

/// Matches by the last segment only: it decides whether an item gets `context`, and an extra
/// `context` is harmless. The expander's own `is_spec_attr` (thrust-macros/src/context.rs) moves
/// attributes and so takes only Thrust's paths as written; do not unify the two.
fn is_spec_attr(attr: &syn::Attribute) -> bool {
    attr.path().segments.last().is_some_and(|segment| {
        let is = |name: &&str| segment.ident == name;
        clause_attr_names::CLAUSE_ATTRS.iter().any(is) || ITEM_SPEC_ATTRS.iter().any(is)
    })
}

/// The names a formula may use to refer to the host's generics, plus `extra`.
fn generic_names(generics: &syn::Generics, extra: &[&str]) -> Vec<String> {
    let params = generics.params.iter().filter_map(|param| match param {
        syn::GenericParam::Type(param) => Some(param.ident.to_string()),
        syn::GenericParam::Const(param) => Some(param.ident.to_string()),
        syn::GenericParam::Lifetime(_) => None,
    });
    params
        .chain(extra.iter().map(|name| (*name).to_owned()))
        .collect()
}

/// Whether a function with these attributes, this signature and this body needs the attribute:
/// the body asks for it (a loop invariant, a `block_contract!` in a generic or associated
/// function, a formula naming a generic, a formula that reads a variable of the function without
/// a binder for it), or it holds a formula macro, which the attribute gives `Model` bounds, and
/// its own specification names a generic and relies on them.
fn needs_context(
    attrs: &[syn::Attribute],
    sig: &syn::Signature,
    body: &syn::Block,
    generics: &[String],
) -> bool {
    let mut finder = Finder {
        generics,
        declared: declared_names(sig, body),
        found: false,
        has_formula: false,
    };
    finder.visit_block(body);
    let spec_names_generic = attrs
        .iter()
        .filter(|attr| is_spec_attr(attr))
        .any(|attr| finder.names_generic(attr.meta.to_token_stream()));
    finder.found || (finder.has_formula && spec_names_generic)
}

/// The names the parameters and the body of a function declare, anywhere in it.
fn declared_names(sig: &syn::Signature, body: &syn::Block) -> Vec<String> {
    struct Names(Vec<String>);
    impl<'ast> Visit<'ast> for Names {
        fn visit_pat(&mut self, pat: &'ast syn::Pat) {
            self.0.extend(formula_free_names::pattern_names(pat));
        }
        fn visit_receiver(&mut self, _: &'ast syn::Receiver) {
            self.0.push("self".to_owned());
        }
    }
    let mut names = Names(Vec::new());
    for input in &sig.inputs {
        names.visit_fn_arg(input);
    }
    names.visit_block(body);
    names.0
}

/// Whether a formula macro with these tokens reads a variable that `declared` holds, or a
/// parameter's entry value, without a binder for it, or has no binder list: the attribute fills
/// the binders from scope.
fn reads_scope(tokens: TokenStream, declared: &[String]) -> bool {
    use formula_free_names::{binder_bars, formula_free_names, formula_tokens, written_binders};
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let Some(bars) = binder_bars(&tokens) else {
        return true;
    };
    let Some(free) = formula_free_names(formula_tokens(&tokens, Some(bars))) else {
        return false;
    };
    let written = written_binders(&tokens, bars);
    let reads_var = free.vars.iter().any(|var| {
        let name = var.to_string();
        !written.contains(&name) && declared.contains(&name)
    });
    let reads_entry_value = free
        .entry_values
        .iter()
        .any(|param| !written.contains(&format!("old!({param})")));
    reads_var || reads_entry_value
}

struct Finder<'a> {
    generics: &'a [String],
    /// The names the function declares ([`declared_names`]).
    declared: Vec<String>,
    found: bool,
    has_formula: bool,
}

impl Finder<'_> {
    fn macro_name(mac: &syn::Macro) -> String {
        mac.path
            .segments
            .last()
            .map(|segment| segment.ident.to_string())
            .unwrap_or_default()
    }

    fn names_generic(&self, tokens: TokenStream) -> bool {
        tokens.into_iter().any(|tree| match tree {
            TokenTree::Ident(ident) => self.generics.iter().any(|name| ident == name),
            TokenTree::Group(group) => self.names_generic(group.stream()),
            TokenTree::Punct(_) | TokenTree::Literal(_) => false,
        })
    }

    /// Whether a `closure!` call with these tokens, in a function with generics, leaves a type
    /// of its closure to inference: its clauses are then typed in the function, at types that may
    /// mention the generics, so the function needs the `Model` bounds the attribute adds. A call
    /// that does not parse is left to the expander, which reports it.
    fn inferred_closure_in_generic_host(&self, tokens: TokenStream) -> bool {
        use syn::parse::Parser as _;
        if self.generics.is_empty() {
            return false;
        }
        let parse = |input: syn::parse::ParseStream| -> syn::Result<bool> {
            let mut has_ensures = false;
            while input.peek(syn::Ident) && input.peek2(syn::token::Paren) {
                has_ensures |= input.parse::<syn::Ident>()? == "ensures";
                input.parse::<proc_macro2::Group>()?;
                input.parse::<Option<syn::Token![,]>>()?;
            }
            let closure: syn::ExprClosure = input.parse()?;
            input.parse::<TokenStream>()?;
            Ok(leaves_types_to_inference(&closure, has_ensures))
        };
        parse.parse2(tokens).unwrap_or(false)
    }
}

impl<'ast> Visit<'ast> for Finder<'_> {
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let name = Self::macro_name(mac);
        let formula = FORMULA_MACROS.contains(&name.as_str());
        // the expander reports an attribute lost in the arguments of this macro
        if block_attr_scan::lost_block_attribute(mac.tokens.clone()).is_some() {
            self.found = true;
        }
        let hoisted = HOISTED_MACROS.contains(&name.as_str());
        // The arguments of a lemma use may hold a `ghost!` (`use_lemma!(lemma(ghost!(..), n))`).
        if name == "use_lemma" {
            if let Ok(call) = mac.parse_body::<syn::Expr>() {
                self.visit_expr(&call);
            }
        }
        self.has_formula |= formula;
        if name == "closure" && self.inferred_closure_in_generic_host(mac.tokens.clone()) {
            self.found = true;
        }
        if (hoisted && !self.generics.is_empty())
            || (formula && self.names_generic(mac.tokens.clone()))
            || (formula && name != "closure" && reads_scope(mac.tokens.clone(), &self.declared))
        {
            self.found = true;
        }
    }

    /// A closure with clause attributes is a `closure!` written another way, and needs the
    /// context where the `closure!` would.
    fn visit_expr_closure(&mut self, closure: &'ast syn::ExprClosure) {
        let has_clause = closure
            .attrs
            .iter()
            .any(|attr| clause_of_attribute(attr).is_some());
        if has_clause {
            self.has_formula = true;
            let has_ensures = closure
                .attrs
                .iter()
                .any(|attr| clause_of_attribute(attr) == Some("ensures"));
            if self.names_generic(closure.to_token_stream())
                || (!self.generics.is_empty() && leaves_types_to_inference(closure, has_ensures))
            {
                self.found = true;
            }
        }
        syn::visit::visit_expr_closure(self, closure);
    }

    fn visit_expr_macro(&mut self, expr: &'ast syn::ExprMacro) {
        self.found |= is_attributed_block_contract(&expr.attrs, &expr.mac);
        syn::visit::visit_expr_macro(self, expr);
    }

    fn visit_stmt_macro(&mut self, stmt: &'ast syn::StmtMacro) {
        self.found |= is_attributed_block_contract(&stmt.attrs, &stmt.mac);
        syn::visit::visit_stmt_macro(self, stmt);
    }

    fn visit_expr_for_loop(&mut self, expr: &'ast syn::ExprForLoop) {
        let opening = expr.body.stmts.first().and_then(|stmt| match stmt {
            syn::Stmt::Macro(stmt) => Some(&stmt.mac),
            _ => None,
        });
        if opening
            .is_some_and(|mac| LOOP_INVARIANT_MACROS.contains(&Self::macro_name(mac).as_str()))
        {
            self.found = true;
        }
        syn::visit::visit_expr_for_loop(self, expr);
    }
}

/// Whether `mac` is a `block_contract!` call with attributes written on it. The macro does not see
/// them, and rustc drops an inert one such as `#[thrust::trusted]` without a word, so
/// `#[thrust_macros::context]` reads them.
fn is_attributed_block_contract(attrs: &[syn::Attribute], mac: &syn::Macro) -> bool {
    !attrs.is_empty() && HOISTED_MACROS.contains(&Finder::macro_name(mac).as_str())
}

#[cfg(test)]
mod tests {
    use super::{inject, ATTRIBUTE, INJECTED_MARK};

    fn gets_context(source: &str) -> bool {
        inject(source).contains(ATTRIBUTE.trim_end())
    }

    #[test]
    fn inserted_attribute_carries_the_mark() {
        assert!(ATTRIBUTE.contains(INJECTED_MARK));
    }

    #[test]
    fn closure_naming_a_type_parameter_of_its_function() {
        assert!(gets_context(
            "fn g<D>(d: D) { let f = #[ensures(true)] |x: D| x; }"
        ));
    }

    #[test]
    fn closure_naming_a_type_parameter_of_its_impl_or_self() {
        assert!(gets_context(
            "impl<D> S<D> { fn m(&self, d: D) { let f = #[ensures(true)] |x: D| x; } }"
        ));
        assert!(gets_context(
            "impl S { fn m(&self) { let f = #[ensures(true)] |x: &Self| 0; } }"
        ));
    }

    #[test]
    fn closure_naming_a_const_parameter() {
        assert!(gets_context(
            "fn g<const N: usize>() { let f = #[ensures(result == N)] || -> usize { N }; }"
        ));
    }

    #[test]
    fn closure_naming_no_generic() {
        assert!(!gets_context(
            "fn g<D>(d: D) { let f = #[ensures(result > 0)] |x: i64| -> i64 { 1 }; }"
        ));
    }

    #[test]
    fn closure_leaving_a_type_to_inference_in_a_generic_host() {
        assert!(gets_context(
            "fn g<D>(d: D) { let f = #[ensures(result == x)] |x| x; }"
        ));
        assert!(gets_context(
            "fn g<D>(d: D) { let f = thrust_macros::closure!(requires(true), |x| x); }"
        ));
        assert!(gets_context(
            "fn g<D>(d: D) { let f = thrust_macros::closure!(ensures(true), |x: i64| 1); }"
        ));
        assert!(gets_context(
            "impl<D> S<D> { fn m(&self) { let f = #[requires(true)] move |x| x; } }"
        ));
    }

    #[test]
    fn closure_leaving_a_type_to_inference_in_a_host_without_generics() {
        assert!(!gets_context(
            "fn g(d: i64) { let f = #[ensures(result == x)] |x| x; }"
        ));
        assert!(!gets_context(
            "fn g(d: i64) { let f = thrust_macros::closure!(ensures(true), |x| x); }"
        ));
    }

    #[test]
    fn closure_with_its_types_written_in_a_generic_host() {
        assert!(!gets_context(
            "fn g<D>(d: D) { let f = thrust_macros::closure!(ensures(true), |x: i64| -> i64 { 1 }); }"
        ));
        assert!(!gets_context(
            "fn g<D>(d: D) { let f = #[requires(true)] |x: i64| 1; }"
        ));
    }

    #[test]
    fn clause_attribute_paths_of_the_expander() {
        let host = |attr: &str| format!("fn g<D>(d: D) {{ let f = {attr} |x: D| x; }}");
        assert!(gets_context(&host("#[thrust_macros::ensures(true)]")));
        assert!(gets_context(&host(
            "#[::thrust_macros::closure_hist_inv(true)]"
        )));
        assert!(!gets_context(&host("#[other::ensures(true)]")));
        assert!(!gets_context(&host("#[thrust::trusted]")));
    }

    #[test]
    fn attributed_block_contract_in_the_arguments_of_a_macro() {
        let host = |args: &str| format!("fn g() {{ twice!({args}); }}");
        assert!(gets_context(&host(
            "#[thrust::trusted] thrust_macros::block_contract!(|| {})"
        )));
        assert!(gets_context(&host(
            "#[thrust::callable] #[inline] ::thrust_macros::block_contract!(|| {})"
        )));
        assert!(gets_context(&host(
            "[(#[thrust::trusted] block_contract!(|| {}))]"
        )));
        // a clause attribute makes rustc expand the call; another path or attribute is not Thrust's
        assert!(!gets_context(&host(
            "#[thrust::trusted] #[thrust_macros::ensures(true)] block_contract!(|| {})"
        )));
        assert!(!gets_context(&host(
            "#[thrust::trusted] other::block_contract!(|| {})"
        )));
        assert!(!gets_context(&host("#[thrust::trusted] f(|| {})")));
        assert!(!gets_context(&host("#[inline] block_contract!(|| {})")));
    }
}
