//! Reading a formula of a specification macro: the variables it reads without a binder, the
//! binder list of a formula macro, and `==>` as the assignment that has the implication's
//! precedence and associativity. `thrust-macros` expands formulas with it, and the driver's
//! loader puts `#[thrust_macros::context]` on the hosts of exactly the formulas whose binders
//! `context` fills from the declarations in scope.

use proc_macro2::{Delimiter, Group, Punct, Spacing, TokenStream, TokenTree};
use syn::visit::Visit;

/// The variables a formula reads that it does not bind itself, each by its first occurrence, and
/// the parameters `x` of the `old!(x)` it reads.
#[derive(Default)]
pub struct FreeNames {
    pub vars: Vec<proc_macro2::Ident>,
    pub entry_values: Vec<proc_macro2::Ident>,
}

/// The positions of the two `|` that delimit the binder list of a formula macro's tokens: a
/// closure (`|x: T| ..`, `|| ..`), or one after the local types of a statement (`<P: ..> |..| ..`);
/// `None` for a formula written without a binder list.
pub fn binder_bars(tokens: &[TokenTree]) -> Option<(usize, usize)> {
    let open = match tokens.first()? {
        TokenTree::Punct(p) if p.as_char() == '|' => 0,
        TokenTree::Punct(p) if p.as_char() == '<' => after_angle_brackets(tokens)?,
        _ => return None,
    };
    let close = tokens
        .iter()
        .enumerate()
        .skip(open + 1)
        .find(|(_, token)| matches!(token, TokenTree::Punct(p) if p.as_char() == '|'))?
        .0;
    Some((open, close))
}

/// The position of the `|` right after the `<..>` that `tokens` opens with, if one follows it.
fn after_angle_brackets(tokens: &[TokenTree]) -> Option<usize> {
    let mut depth = 0usize;
    let mut after_minus = false;
    for (i, token) in tokens.iter().enumerate() {
        let TokenTree::Punct(p) = token else {
            after_minus = false;
            continue;
        };
        match p.as_char() {
            '<' => depth += 1,
            '>' if !after_minus => {
                depth -= 1;
                if depth == 0 {
                    return matches!(tokens.get(i + 1), Some(TokenTree::Punct(bar)) if bar.as_char() == '|')
                        .then_some(i + 1);
                }
            }
            _ => {}
        }
        after_minus = p.as_char() == '-' && p.spacing() == Spacing::Joint;
    }
    None
}

/// The formula of a formula macro's tokens: what follows the binder list, the block of a ghost
/// term with a written type (`|..| -> T { .. }`) included, or the whole tokens without one.
pub fn formula_tokens(tokens: &[TokenTree], bars: Option<(usize, usize)>) -> TokenStream {
    let Some((_, close)) = bars else {
        return tokens.iter().cloned().collect();
    };
    let rest = &tokens[close + 1..];
    let has_return_type = matches!(rest.first(), Some(TokenTree::Punct(p)) if p.as_char() == '-');
    match rest.last() {
        Some(block @ TokenTree::Group(_)) if has_return_type => block.clone().into(),
        _ => rest.iter().cloned().collect(),
    }
}

/// The variables and the `old!` entry values the binder list between `bars` declares.
pub fn written_binders(tokens: &[TokenTree], bars: (usize, usize)) -> Vec<String> {
    let (open, close) = bars;
    let header: TokenStream = tokens[open..=close].iter().cloned().collect();
    let Ok(closure) = syn::parse2::<syn::ExprClosure>(quote::quote!(#header ())) else {
        return Vec::new();
    };
    closure
        .inputs
        .iter()
        .filter_map(|input| {
            let syn::Pat::Type(pat_type) = input else {
                return None;
            };
            match &*pat_type.pat {
                syn::Pat::Ident(pat_ident) => Some(pat_ident.ident.to_string()),
                syn::Pat::Macro(pat_macro) if is_old(&pat_macro.mac) => pat_macro
                    .mac
                    .parse_body_with(syn::ext::IdentExt::parse_any)
                    .ok()
                    .map(|x: syn::Ident| format!("old!({x})")),
                _ => None,
            }
        })
        .collect()
}

/// The names `pat` binds. An identifier alone, without `mut`, `ref` or a subpattern, whose name
/// starts with an upper-case letter is not among them: rustc reads it as a path to a constant or
/// a unit variant (`ZERO`, `None`) wherever one is in scope, and the `non_upper_case_globals` and
/// `non_snake_case` lints keep the names of constants and of variables apart.
pub fn pattern_names(pat: &syn::Pat) -> Vec<String> {
    struct Names(Vec<String>);
    impl<'ast> Visit<'ast> for Names {
        fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
            if !reads_as_path(pat) {
                self.0.push(pat.ident.to_string());
            }
            syn::visit::visit_pat_ident(self, pat);
        }
    }
    let mut names = Names(Vec::new());
    names.visit_pat(pat);
    names.0
}

/// Whether rustc reads the identifier pattern `pat` as a path rather than a binding, by the
/// convention [`pattern_names`] states.
pub fn reads_as_path(pat: &syn::PatIdent) -> bool {
    pat.by_ref.is_none()
        && pat.mutability.is_none()
        && pat.subpat.is_none()
        && pat.ident.to_string().starts_with(char::is_uppercase)
}

/// The free names of `formula`, or `None` when it does not parse as an expression.
pub fn formula_free_names(formula: TokenStream) -> Option<FreeNames> {
    let expr: syn::Expr = syn::parse2(arrows_as_assignments(formula)).ok()?;
    let mut finder = FreeNameFinder::default();
    finder.visit_expr(&expr);
    Some(finder.names)
}

fn is_old(mac: &syn::Macro) -> bool {
    mac.path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == "old")
}

#[derive(Default)]
struct FreeNameFinder {
    /// The names the closures, `let`s and `match` arms around the current expression bind.
    bound: Vec<String>,
    names: FreeNames,
}

impl FreeNameFinder {
    fn read(&mut self, ident: &proc_macro2::Ident) {
        let name = ident.to_string();
        if self.bound.contains(&name) || self.names.vars.iter().any(|var| *var == name) {
            return;
        }
        self.names.vars.push(ident.clone());
    }

    fn bind(&mut self, pat: &syn::Pat) {
        self.bound.extend(pattern_names(pat));
    }

    /// The tokens of a macro argument that does not parse as expressions: each identifier that
    /// is not a field, a path segment, a label, a macro, a callee or a typed binding.
    fn read_tokens(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        for (i, token) in tokens.iter().enumerate() {
            let ident = match token {
                TokenTree::Group(group) => {
                    self.read_tokens(group.stream());
                    continue;
                }
                TokenTree::Ident(ident) => ident,
                TokenTree::Punct(_) | TokenTree::Literal(_) => continue,
            };
            let prev = i.checked_sub(1).and_then(|j| tokens.get(j));
            let after_access = matches!(prev, Some(TokenTree::Punct(p)) if matches!(p.as_char(), '.' | ':' | '\''));
            let before_use = match tokens.get(i + 1) {
                Some(TokenTree::Punct(p)) => matches!(p.as_char(), ':' | '!'),
                Some(TokenTree::Group(g)) => g.delimiter() == Delimiter::Parenthesis,
                _ => false,
            };
            let lower = ident
                .to_string()
                .starts_with(|c: char| c.is_lowercase() || c == '_');
            if !after_access && !before_use && lower {
                self.read(ident);
            }
        }
    }
}

impl<'ast> Visit<'ast> for FreeNameFinder {
    fn visit_expr_closure(&mut self, closure: &'ast syn::ExprClosure) {
        let outer = self.bound.len();
        for input in &closure.inputs {
            self.bind(input);
        }
        self.visit_expr(&closure.body);
        self.bound.truncate(outer);
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        let outer = self.bound.len();
        for stmt in &block.stmts {
            self.visit_stmt(stmt);
        }
        self.bound.truncate(outer);
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        if let Some(init) = &local.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.bind(&local.pat);
    }

    fn visit_arm(&mut self, arm: &'ast syn::Arm) {
        let outer = self.bound.len();
        self.bind(&arm.pat);
        self.visit_pat(&arm.pat);
        self.visit_expr(&arm.body);
        self.bound.truncate(outer);
    }

    fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
        if path.qself.is_some() || path.path.leading_colon.is_some() {
            return;
        }
        let [segment] = path.path.segments.iter().collect::<Vec<_>>()[..] else {
            return;
        };
        if matches!(segment.arguments, syn::PathArguments::None) {
            self.read(&segment.ident);
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if is_old(mac) {
            if let Ok(param) = mac.parse_body_with(syn::ext::IdentExt::parse_any) {
                let param: syn::Ident = param;
                if !self.names.entry_values.contains(&param) {
                    self.names.entry_values.push(param);
                }
            }
            return;
        }
        match parse_arguments(arrows_as_assignments(mac.tokens.clone())) {
            Ok(args) => args.iter().for_each(|arg| self.visit_expr(arg)),
            Err(_) => self.read_tokens(mac.tokens.clone()),
        }
    }
}

/// The comma-separated expressions that `tokens` hold, as the arguments of a macro call; an error
/// where they are not (`vec![x; n]`, `matches!(x, Some(_))`).
pub fn parse_arguments(
    tokens: TokenStream,
) -> syn::Result<syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>> {
    let parser = syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated;
    syn::parse::Parser::parse2(parser, tokens)
}

/// The arguments of a macro call that is not a specification macro, where they read as
/// comma-separated expressions: the calls (`assert_eq!`, `assert!`, `format!`) whose arguments are
/// ordinary code, which the driver and `context` treat as code outside a macro. The specification
/// macros hold formulas, which their own rules read; `use_lemma!` is one of them.
pub fn plain_macro_arguments(
    mac: &syn::Macro,
) -> Option<syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>> {
    use crate::names::{has_role, Role};
    let name = mac.path.segments.last()?.ident.to_string();
    let is_spec = [
        Role::FormulaMacro,
        Role::BlockContractMacro,
        Role::FormattedMacro,
    ]
    .iter()
    .any(|role| has_role(&name, *role));
    if is_spec {
        return None;
    }
    parse_arguments(mac.tokens.clone()).ok()
}

/// `input` with every contiguous `==>` (the puncts `=`, `=`, `>`) replaced by a single `=`, in
/// every delimiter group, so that a formula parses as an expression: the assignment has the
/// precedence and the associativity of the implication. `==`, `=>`, `>=` and `->` do not match the
/// triple, nor does a spaced-out `= = >` or `== >`.
pub fn arrows_as_assignments(input: TokenStream) -> TokenStream {
    let mut out = TokenStream::new();
    let mut iter = input.into_iter().peekable();
    while let Some(tt) = iter.next() {
        match tt {
            TokenTree::Group(group) => {
                let inner = arrows_as_assignments(group.stream());
                let mut new_group = Group::new(group.delimiter(), inner);
                new_group.set_span(group.span());
                out.extend([TokenTree::Group(new_group)]);
            }
            TokenTree::Punct(p) if p.as_char() == '=' && p.spacing() == Spacing::Joint => {
                let mut lookahead = iter.clone();
                let is_arrow = matches!(lookahead.next(), Some(TokenTree::Punct(p2)) if p2.as_char() == '=' && p2.spacing() == Spacing::Joint)
                    && matches!(lookahead.next(), Some(TokenTree::Punct(p3)) if p3.as_char() == '>');
                if is_arrow {
                    iter.next();
                    iter.next();
                    let mut eq = Punct::new('=', Spacing::Alone);
                    eq.set_span(p.span());
                    out.extend([TokenTree::Punct(eq)]);
                } else {
                    out.extend([TokenTree::Punct(p)]);
                }
            }
            other => out.extend([other]),
        }
    }
    out
}

/// Rejects a bare assignment `=` anywhere in `input`. Desugaring turns `==>` into
/// `=`, so a genuine `=` would be read as an implication; since assignment is
/// meaningless in a formula we reject it up front. A genuine `=` is a lone
/// `Punct('=')` with [`Spacing::Alone`] not preceded by a joint punct, which
/// excludes the `=`s of `==`, `!=`, `<=`, `>=`, and `==>`.
pub fn reject_bare_assignment(input: &TokenStream) -> syn::Result<()> {
    reject_bare_assignment_in(input, false)
}

/// [`reject_bare_assignment`] of the tokens of a group; the `=` of a `let` statement, which starts
/// a statement of a block (`in_block`), is left to the analyzer, which says that a formula has no
/// statements.
fn reject_bare_assignment_in(input: &TokenStream, in_block: bool) -> syn::Result<()> {
    let mut prev_joint = false;
    let mut at_statement_start = in_block;
    let mut in_let = false;
    for tt in input.clone() {
        let starts_statement = std::mem::replace(&mut at_statement_start, false);
        match tt {
            TokenTree::Group(g) => {
                let is_block = g.delimiter() == Delimiter::Brace;
                reject_bare_assignment_in(&g.stream(), is_block)?;
                prev_joint = false;
                at_statement_start = in_block && is_block;
            }
            TokenTree::Punct(p) => {
                let is_assignment =
                    p.as_char() == '=' && p.spacing() == Spacing::Alone && !prev_joint;
                if is_assignment && !std::mem::replace(&mut in_let, false) {
                    return Err(syn::Error::new(
                        p.span(),
                        "`=` is not allowed in a formula; use `==` for equality or `==>` for implication",
                    ));
                }
                prev_joint = p.spacing() == Spacing::Joint;
                if p.as_char() == ';' {
                    in_let = false;
                    at_statement_start = in_block;
                }
            }
            TokenTree::Ident(ident) => {
                in_let |= starts_statement && ident == "let";
                prev_joint = false;
            }
            TokenTree::Literal(_) => prev_joint = false,
        }
    }
    Ok(())
}

/// The width of `==>` and of `>>=` is the same, so a position in the text of a formula is a
/// position in its [`parse_text`] stand-in.
fn arrows_as_shift_assignments(text: &str) -> String {
    text.replace("==>", ">>=")
}

/// The expression written in `text`, a formula of a specification as it is written in the source,
/// where `==>` is read as `>>=`: the operator of the same width, so that the byte offsets of
/// `text` stay valid in the parse, which binds as loosely as the implication and also to the
/// right. A written `>>=` reads as `==>` as well; the caller rejects one if it matters.
pub fn parse_text(text: &str) -> syn::Result<syn::Expr> {
    syn::parse_str(&arrows_as_shift_assignments(text))
}

/// The comma-separated expressions written in `text`, as [`parse_text`] reads each.
pub fn parse_args_text(
    text: &str,
) -> syn::Result<syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>> {
    use syn::parse::Parser as _;
    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
        .parse_str(&arrows_as_shift_assignments(text))
}

/// Whether `op` binds tighter than `parent`; an operator this does not know binds no tighter.
pub fn binds_tighter(op: &syn::BinOp, parent: &syn::BinOp) -> bool {
    matches!((precedence(op), precedence(parent)), (Some(a), Some(b)) if a > b)
}

/// How tightly `op` binds, as in Rust; `>>=`, which stands for `==>` (see [`parse_text`]), is the loosest. syn's
/// `BinOp` is `non_exhaustive`, so an operator a later syn adds has none, and its chain is
/// kept as written.
pub fn precedence(op: &syn::BinOp) -> Option<u8> {
    Some(match op {
        syn::BinOp::AddAssign(_)
        | syn::BinOp::SubAssign(_)
        | syn::BinOp::MulAssign(_)
        | syn::BinOp::DivAssign(_)
        | syn::BinOp::RemAssign(_)
        | syn::BinOp::BitXorAssign(_)
        | syn::BinOp::BitAndAssign(_)
        | syn::BinOp::BitOrAssign(_)
        | syn::BinOp::ShlAssign(_)
        | syn::BinOp::ShrAssign(_) => 0,
        syn::BinOp::Or(_) => 1,
        syn::BinOp::And(_) => 2,
        syn::BinOp::Eq(_)
        | syn::BinOp::Lt(_)
        | syn::BinOp::Le(_)
        | syn::BinOp::Ne(_)
        | syn::BinOp::Ge(_)
        | syn::BinOp::Gt(_) => 3,
        syn::BinOp::BitOr(_) => 4,
        syn::BinOp::BitXor(_) => 5,
        syn::BinOp::BitAnd(_) => 6,
        syn::BinOp::Shl(_) | syn::BinOp::Shr(_) => 7,
        syn::BinOp::Add(_) | syn::BinOp::Sub(_) => 8,
        syn::BinOp::Mul(_) | syn::BinOp::Div(_) | syn::BinOp::Rem(_) => 9,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_bare_assignment() {
        for s in [
            "a = b",
            "f(x = y)",
            "{ let a = b; a = c }",
            "{ if let Some(a) = b { a } else { c } }",
        ] {
            assert!(reject_bare_assignment(&s.parse().unwrap()).is_err(), "{s}");
        }
    }

    #[test]
    fn accepts_implication_and_comparisons() {
        for s in [
            "a ==> b",
            "a == b",
            "a != b",
            "a <= b ==> c >= d",
            "f(x == y)",
            "{ let a: T = b; f(a); let c = a; c == b }",
        ] {
            assert!(reject_bare_assignment(&s.parse().unwrap()).is_ok(), "{s}");
        }
    }
}
