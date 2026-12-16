//! The binders a formula macro leaves out, filled from the declarations in scope.
//!
//! Under `#[thrust_macros::context]` a formula (`invariant!`, `partial_invariant!`,
//! `proof_assert!`, `assume!`, `ghost!`, `choose!`) may name the variables in scope without a
//! binder for them, as Creusot's `proof_assert!`, Prusti's `prusti_assert!` and Verus's `assert`
//! do: `proof_assert!(x <= y)`, or `proof_assert!(|d: &Data| ..)` with only some of them written.
//! The formula is lifted into an item that rustc type-checks apart from the host, so each name
//! needs its type there; [`Scope`] takes it from the declaration the name resolves to, kept as the
//! context's walk passes the function's parameters and `let`s. A declaration that does not write
//! the type (`let i = 0`, a pattern) cannot give one, and the formula names it in its binder list.
//! The analyzer binds each binder to the variable of its name and stops when the types differ.

use proc_macro2::{TokenStream, TokenTree};
use quote::quote;

use crate::formula_free_names::{binder_bars, formula_free_names, formula_tokens, written_binders};

/// The declarations in scope at a point of a function body, innermost last; each with its type
/// when its declaration gives one.
#[derive(Default)]
pub struct Scope {
    frames: Vec<Vec<(String, Option<syn::Type>)>>,
}

impl Scope {
    /// The scope at the start of the body of a function with signature `sig`: its parameters.
    pub fn of_fn(sig: &syn::Signature) -> Self {
        let mut scope = Scope {
            frames: vec![Vec::new()],
        };
        for input in &sig.inputs {
            match input {
                syn::FnArg::Receiver(receiver) => {
                    scope.declare("self".to_owned(), receiver_type(receiver))
                }
                syn::FnArg::Typed(pat_type) => scope.declare_pat(&pat_type.pat, Some(&pat_type.ty)),
            }
        }
        scope
    }

    pub fn enter(&mut self) {
        self.frames.push(Vec::new());
    }

    pub fn leave(&mut self) {
        self.frames.pop();
    }

    fn declare(&mut self, name: String, ty: Option<syn::Type>) {
        if self.frames.is_empty() {
            self.enter();
        }
        let ty = ty.filter(is_writable);
        self.frames.last_mut().expect("a frame").push((name, ty));
    }

    /// Declares the names `pat` binds: a name alone takes `ty`, the others no type.
    pub fn declare_pat(&mut self, pat: &syn::Pat, ty: Option<&syn::Type>) {
        match pat {
            syn::Pat::Ident(pat_ident) if pat_ident.subpat.is_none() => {
                self.declare(pat_ident.ident.to_string(), ty.cloned())
            }
            syn::Pat::Type(pat_type) => self.declare_pat(&pat_type.pat, Some(&pat_type.ty)),
            pat => {
                struct Idents(Vec<String>);
                impl<'ast> syn::visit::Visit<'ast> for Idents {
                    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
                        self.0.push(pat.ident.to_string());
                        syn::visit::visit_pat_ident(self, pat);
                    }
                }
                let mut idents = Idents(Vec::new());
                syn::visit::Visit::visit_pat(&mut idents, pat);
                for name in idents.0 {
                    self.declare(name, None);
                }
            }
        }
    }

    /// Declares the names `local` binds, typed by its pattern or by what its initializer
    /// writes ([`Self::written_type`]); call it before the initializer is expanded.
    pub fn declare_local(&mut self, local: &syn::Local) {
        let init_ty = match &local.init {
            Some(init) if init.diverge.is_none() => self.written_type(&init.expr),
            _ => None,
        };
        self.declare_pat(&local.pat, init_ty.as_ref());
    }

    /// The type an initializer writes: a variable's declared type, a cast's, a suffixed
    /// literal's, a reference to a typed variable, or `Ghost<T>` of a `ghost!` or `choose!` written
    /// `|..| -> T ..`.
    fn written_type(&self, expr: &syn::Expr) -> Option<syn::Type> {
        match expr {
            syn::Expr::Path(path) => {
                let ident = path.path.get_ident()?;
                self.lookup(&ident.to_string())?.cloned()
            }
            syn::Expr::Cast(cast) => Some((*cast.ty).clone()),
            syn::Expr::Reference(reference) => {
                let ty = self.written_type(&reference.expr)?;
                Some(match reference.mutability {
                    Some(_) => syn::parse_quote!(&mut #ty),
                    None => syn::parse_quote!(&#ty),
                })
            }
            syn::Expr::Lit(lit) => match &lit.lit {
                syn::Lit::Int(int) if !int.suffix().is_empty() => syn::parse_str(int.suffix()).ok(),
                syn::Lit::Bool(_) => Some(syn::parse_quote!(bool)),
                _ => None,
            },
            syn::Expr::Macro(mac) => ghost_type(&mac.mac),
            syn::Expr::Paren(paren) => self.written_type(&paren.expr),
            _ => None,
        }
    }

    /// The declaration `name` resolves to: `None` when it is not declared, `Some(None)` when its
    /// declaration gives no type.
    fn lookup(&self, name: &str) -> Option<Option<&syn::Type>> {
        self.frames
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().rev())
            .find(|(declared, _)| declared == name)
            .map(|(_, ty)| ty.as_ref())
    }

    /// The declared type of the function parameter `name`.
    fn param_type(&self, name: &str) -> Option<&syn::Type> {
        self.frames
            .first()?
            .iter()
            .find(|(declared, _)| declared == name)?
            .1
            .as_ref()
    }

    /// `tokens`, a formula macro's, with a binder `x: T` for each variable `x` the formula reads
    /// that its binder list does not declare and that is declared in scope with the type `T`,
    /// and, when `entry_values`, `old!(x): T` for each `old!(x)` it reads without a binder, `T`
    /// the type of the parameter `x`; these come ahead of the written binders, in the order the
    /// formula reads them. A formula written without a binder list gets one. Tokens that need no
    /// binder are returned as they are.
    pub fn fill_binders(
        &self,
        tokens: TokenStream,
        entry_values: bool,
    ) -> syn::Result<TokenStream> {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let bars = binder_bars(&tokens);
        let formula = formula_tokens(&tokens, bars);
        let Some(free) = formula_free_names(formula.clone()) else {
            return Ok(tokens.into_iter().collect());
        };
        let written = bars
            .map(|bars| written_binders(&tokens, bars))
            .unwrap_or_default();
        let mut added = Vec::new();
        for var in &free.vars {
            let name = var.to_string();
            if written.contains(&name) {
                continue;
            }
            match self.lookup(&name) {
                None => {}
                Some(None) => return Err(untyped_error(var)),
                Some(Some(ty)) => added.push(quote!(#var: #ty)),
            }
        }
        for param in free.entry_values.iter().filter(|_| entry_values) {
            if written.contains(&format!("old!({param})")) {
                continue;
            }
            if let Some(ty) = self.param_type(&param.to_string()) {
                added.push(quote!(old!(#param): #ty));
            }
        }
        let Some((open, close)) = bars else {
            return Ok(quote!(| #(#added),* | #formula));
        };
        if added.is_empty() {
            return Ok(tokens.into_iter().collect());
        }
        let before: TokenStream = tokens[..=open].iter().cloned().collect();
        let after: TokenStream = tokens[open + 1..].iter().cloned().collect();
        let separator = (close > open + 1).then(|| quote!(,));
        Ok(quote!(#before #(#added),* #separator #after))
    }
}

/// The type of the receiver `self` that `receiver` declares, or `None` for a notation this
/// crate does not know.
fn receiver_type(receiver: &syn::Receiver) -> Option<syn::Type> {
    match &receiver.kind {
        syn::ReceiverKind::Value => Some(syn::parse_quote!(Self)),
        syn::ReceiverKind::Reference(_, lifetime, mutability) => {
            Some(syn::parse_quote!(& #lifetime #mutability Self))
        }
        syn::ReceiverKind::Typed(_, ty) => Some((**ty).clone()),
        _ => None,
    }
}

fn untyped_error(var: &proc_macro2::Ident) -> syn::Error {
    syn::Error::new(
        var.span(),
        format!(
            "the formula reads `{var}`, whose declaration here does not write its type (a `let` \
             without one, a pattern, an untyped closure parameter): name it in the binder list \
             with its type, `|{var}: T| ..`"
        ),
    )
}

/// `Ghost<T>` of a `ghost!(|..| -> T ..)` or `choose!(|..| -> T ..)`.
fn ghost_type(mac: &syn::Macro) -> Option<syn::Type> {
    let name = mac.path.segments.last()?.ident.to_string();
    if name != "ghost" && name != "choose" {
        return None;
    }
    let closure: syn::ExprClosure =
        syn::parse2(crate::formula::wrap_closure_body(mac.tokens.clone())).ok()?;
    let syn::ReturnType::Type(_, ty) = closure.output else {
        return None;
    };
    Some(syn::parse_quote!(crate::thrust_models::Ghost<#ty>))
}

/// Whether `ty` can be written as a binder's type: neither inferred (`_`) anywhere nor an
/// `impl Trait`.
fn is_writable(ty: &syn::Type) -> bool {
    fn writable(tokens: TokenStream) -> bool {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        tokens.iter().enumerate().all(|(i, token)| match token {
            TokenTree::Ident(ident) if ident == "impl" => false,
            // `'_` is a lifetime, not an inferred type
            TokenTree::Ident(ident) if ident == "_" => {
                i > 0 && matches!(&tokens[i - 1], TokenTree::Punct(p) if p.as_char() == '\'')
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => true,
            TokenTree::Group(group) => writable(group.stream()),
        })
    }
    writable(quote!(#ty))
}

/// The error for a formula macro written without a binder list outside
/// `#[thrust_macros::context]`, or `None` for one with a binder list.
pub fn outside_context_error(tokens: &TokenStream) -> Option<syn::Error> {
    let tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
    if binder_bars(&tokens).is_some() {
        return None;
    }
    let span = tokens
        .first()
        .map_or_else(proc_macro2::Span::call_site, |t| t.span());
    Some(syn::Error::new(
        span,
        "a formula without a binder list reads the variables in scope, which needs \
         `#[thrust_macros::context]` on the function: put it there, or write the binders \
         (`|x: T, ..| ..`)",
    ))
}
