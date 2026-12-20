// Which paths are Thrust's `block_contract!`, and the finding of attributes that a call of it
// written in the arguments of another macro loses. This file is a module of thrust-macros and is
// included by the driver's loader (`src/context_inject.rs`), so that the loader puts
// `#[thrust_macros::context]` on the host of such a call and the expander reports it by the same
// rule (a proc-macro crate exports only macros).

use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};

/// Whether `path` is written as a call of Thrust's `block_contract!`: the bare name (a `use`; a
/// path of one segment with a leading `::` names an external crate instead) or
/// `thrust_macros::block_contract`, with or without a leading `::`. An attribute macro cannot
/// resolve a path, so another path that ends in `block_contract` is not taken as Thrust's: it is
/// left to rustc, or refused where the call carries attributes only Thrust's macro reads.
pub fn is_thrust_block_contract(path: &syn::Path) -> bool {
    is_thrust_macro_path(path, "block_contract")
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

/// The attributes that only the `context` expansion reads on a `block_contract!` call: rustc drops
/// them without a word where no `requires` or `ensures` attribute expands the call.
const INERT_CALL_ATTRS: &[&str] = &["trusted", "callable"];

/// Where the tokens (the arguments of another macro, searched through all their groups) write
/// `#[thrust::trusted]` or `#[thrust::callable]` on a Thrust `block_contract!` call that carries
/// no `requires` or `ensures` attribute: the attribute is not read, so the block would be verified
/// as written. A call with such a clause attribute is expanded by rustc itself and keeps its
/// other attributes, so it is not reported.
pub fn lost_block_attribute(tokens: TokenStream) -> Option<Span> {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    let mut i = 0;
    while i < trees.len() {
        let attrs = attribute_run(&trees[i..]);
        if attrs.is_empty() {
            if let TokenTree::Group(group) = &trees[i] {
                if let Some(span) = lost_block_attribute(group.stream()) {
                    return Some(span);
                }
            }
            i += 1;
            continue;
        }
        let after = i + attrs.len() * 2;
        if calls_block_contract(&trees[after..]) {
            let inert = attrs
                .iter()
                .position(|attr| names_any(attr, INERT_CALL_ATTRS));
            let clause = attrs
                .iter()
                .any(|attr| names_any(attr, &["requires", "ensures"]));
            if let (Some(index), false) = (inert, clause) {
                // the bracket group of the attribute
                return Some(trees[i + index * 2 + 1].span());
            }
        }
        i = after;
    }
    None
}

/// The attributes `#[..]` at the start of `trees`, each taking two token trees.
fn attribute_run(trees: &[TokenTree]) -> Vec<syn::Attribute> {
    let mut attrs = Vec::new();
    while let Some(attr) = parse_attr(&trees[attrs.len() * 2..]) {
        attrs.push(attr);
    }
    attrs
}

fn parse_attr(trees: &[TokenTree]) -> Option<syn::Attribute> {
    let (TokenTree::Punct(pound), TokenTree::Group(group)) = (trees.first()?, trees.get(1)?) else {
        return None;
    };
    if pound.as_char() != '#' || group.delimiter() != Delimiter::Bracket {
        return None;
    }
    let tokens: TokenStream = trees[..2].iter().cloned().collect();
    syn::parse::Parser::parse2(syn::Attribute::parse_outer, tokens)
        .ok()?
        .into_iter()
        .next()
}

/// Whether the attribute is `thrust::<name>` (or `::thrust::<name>`) for a name of `names`, or a
/// clause attribute written as [`is_thrust_macro_path`] takes it.
fn names_any(attr: &syn::Attribute, names: &[&str]) -> bool {
    let path = attr.path();
    let segments: Vec<_> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    match segments.as_slice() {
        [krate, name] if krate == "thrust" => names.contains(&name.as_str()),
        _ => names.iter().any(|name| is_thrust_macro_path(path, name)),
    }
}

/// Whether the tokens start with the path of a Thrust `block_contract!` call and its `!`.
fn calls_block_contract(trees: &[TokenTree]) -> bool {
    let len = trees
        .iter()
        .take_while(|tree| match tree {
            TokenTree::Ident(_) => true,
            TokenTree::Punct(punct) => punct.as_char() == ':',
            TokenTree::Group(_) | TokenTree::Literal(_) => false,
        })
        .count();
    let bang = matches!(trees.get(len), Some(TokenTree::Punct(punct)) if punct.as_char() == '!');
    if !bang {
        return false;
    }
    let path: TokenStream = trees[..len].iter().cloned().collect();
    syn::parse2::<syn::Path>(path).is_ok_and(|path| is_thrust_block_contract(&path))
}
