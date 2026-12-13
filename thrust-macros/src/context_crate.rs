//! Expansion of `#![thrust_macros::context_crate]`, injected by the driver as a crate attribute.
//!
//! Puts `#[thrust_macros::context]` on every function, `impl` and `trait` of the crate (inside
//! inline modules too) that contains a Thrust specification macro or attribute and does not
//! carry the attribute already. It only adds the attribute, so rustc expands it the way it
//! expands one the user wrote, before type checking. Items without a specification are left
//! untouched, so no `Model` bound is added to them.

use proc_macro::TokenStream;
use proc_macro2::{TokenStream as TokenStream2, TokenTree};
use quote::ToTokens;

/// Function-like specification macros, written `name!(..)` or `thrust_macros::name!(..)`.
const SPEC_MACROS: &[&str] = &[
    "invariant",
    "partial_invariant",
    "proof_assert",
    "assume",
    "ghost",
    "choose",
    "closure",
    "block_contract",
    "no_structural_invariant",
];
/// Specification attributes, written `#[name(..)]` or `#[thrust_macros::name(..)]`.
const SPEC_ATTRS: &[&str] = &[
    "requires",
    "ensures",
    "_requires_ensures",
    "law",
    "lemma",
    "predicate",
    "logic",
    "variant",
];

pub fn expand(item: TokenStream) -> TokenStream {
    let Ok(segments) = syn::parse::Parser::parse(segment_crate, item.clone()) else {
        return item;
    };
    let mut trees = item.into_iter();
    let mut out = TokenStream::new();
    for segment in segments {
        let original = trees.by_ref().take(segment.trees);
        match segment.rewritten {
            Some(tokens) => {
                original.for_each(drop);
                out.extend(TokenStream::from(tokens));
            }
            None => out.extend(original),
        }
    }
    out
}

/// A run of the crate's top-level token trees (its inner attributes, or one item), and what
/// replaces it if it changed.
struct Segment {
    trees: usize,
    rewritten: Option<TokenStream2>,
}

/// Cuts the crate into segments. A segment that is left as it is keeps its original tokens
/// (`expand` copies them): the items rustc injects (`#[prelude_import] use ..`) behave as
/// rustc made them only with the spans rustc gave them, which printing them through `syn` loses.
fn segment_crate(input: syn::parse::ParseStream) -> syn::Result<Vec<Segment>> {
    let mut segments = Vec::new();
    let start = input.cursor();
    input.call(syn::Attribute::parse_inner)?;
    segments.push(Segment {
        trees: count_trees(start, input.cursor()),
        rewritten: None,
    });
    while !input.is_empty() {
        let start = input.cursor();
        let mut item: syn::Item = input.parse()?;
        segments.push(Segment {
            trees: count_trees(start, input.cursor()),
            rewritten: visit_item(&mut item).then(|| item.into_token_stream()),
        });
    }
    Ok(segments)
}

fn count_trees(mut from: syn::buffer::Cursor, to: syn::buffer::Cursor) -> usize {
    let mut count = 0;
    while from != to {
        let Some((_, next)) = from.token_tree() else {
            break;
        };
        count += 1;
        from = next;
    }
    count
}

/// Adds the attribute where it belongs; returns whether `item` changed.
fn visit_item(item: &mut syn::Item) -> bool {
    match item {
        syn::Item::Mod(module) => {
            let Some((_, inner)) = &mut module.content else {
                return false;
            };
            if module.attrs.iter().any(is_allow_warnings) {
                return false;
            }
            // every item is visited, hence the non-short-circuiting fold
            inner
                .iter_mut()
                .fold(false, |changed, item| visit_item(item) | changed)
        }
        syn::Item::Fn(func) => {
            let tokens = func.to_token_stream();
            add_context(&mut func.attrs, tokens)
        }
        syn::Item::Impl(item_impl) => {
            let tokens = item_impl.to_token_stream();
            add_context(&mut item_impl.attrs, tokens)
        }
        syn::Item::Trait(item_trait) => {
            let tokens = item_trait.to_token_stream();
            add_context(&mut item_trait.attrs, tokens)
        }
        _ => false,
    }
}

/// Puts the attribute first, so that it sees the specification attributes it moves.
fn add_context(attrs: &mut Vec<syn::Attribute>, tokens: TokenStream2) -> bool {
    if attrs
        .iter()
        .any(|attr| is_context(attr) || is_allow_warnings(attr))
        || !has_specification(tokens)
    {
        return false;
    }
    attrs.insert(0, syn::parse_quote!(#[::thrust_macros::context]));
    true
}

/// The driver puts `#[allow(warnings)]` on every item it injects from `std.rs`, which has its own
/// contexts and must keep its spans; a crate item carrying it is skipped as well.
fn is_allow_warnings(attr: &syn::Attribute) -> bool {
    attr.path().is_ident("allow") && attr.meta.to_token_stream().to_string().contains("warnings")
}

fn is_context(attr: &syn::Attribute) -> bool {
    attr.path()
        .segments
        .last()
        .is_some_and(|segment| segment.ident == "context")
}

/// Whether the tokens contain a specification macro call or attribute.
fn has_specification(tokens: TokenStream2) -> bool {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    for (i, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(group) => {
                if has_specification(group.stream()) {
                    return true;
                }
            }
            TokenTree::Ident(ident) => {
                let name = ident.to_string();
                let is_macro_call = matches!(trees.get(i + 1),
                    Some(TokenTree::Punct(p)) if p.as_char() == '!');
                if is_macro_call && SPEC_MACROS.contains(&name.as_str()) {
                    return true;
                }
                if SPEC_ATTRS.contains(&name.as_str()) && opens_attribute(&trees, i) {
                    return true;
                }
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
    false
}

/// Whether the identifier at `i` starts an attribute path: preceded by `#[`, possibly with a
/// `thrust_macros ::` before it. The group `[..]` holding it is visited as a whole, so this
/// looks at the tokens inside it.
fn opens_attribute(trees: &[TokenTree], i: usize) -> bool {
    match i {
        0 => true,
        _ => {
            matches!(&trees[i - 1], TokenTree::Punct(p) if p.as_char() == ':')
                && i >= 3
                && matches!(&trees[i - 3], TokenTree::Ident(id) if id == "thrust_macros")
        }
    }
}
