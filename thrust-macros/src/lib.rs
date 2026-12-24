use proc_macro::TokenStream;
use proc_macro2::{TokenStream as TokenStream2, TokenTree as TokenTree2};

mod apit;
mod block_contract;
mod closure;
mod context;
mod entry_value;
mod fn_outer_item;
mod for_loop;
mod formula;
mod formula_fn_lifting;
mod formula_fn_type_lowering;
mod ghost;
mod invariant;
mod lemma;
mod loop_label;
mod pre_post;
mod rty;
mod scope_binders;
mod spec;

use fn_outer_item::FnOuterItem;
use formula_fn_type_lowering::FormulaFnTypeLowering;
use invariant::Marker;

/// `pre!(f(a, b))` refers to the precondition of the closure `f`, or of the function a path
/// such as `<F as Deref>::deref` names, for arguments `a, b` in a specification.
#[proc_macro]
pub fn pre(input: TokenStream) -> TokenStream {
    expansion(pre_post::expand_pre(input.into()))
}

/// `post!(f(a, b), r)` refers to the postcondition of the closure `f`, or of the function a
/// path names, relating arguments `a, b` to the result `r` in a specification.
#[proc_macro]
pub fn post(input: TokenStream) -> TokenStream {
    expansion(pre_post::expand_post(input.into()))
}

/// `hist_inv!(f, g)` relates two states `f` and `g` of an `FnMut` closure as Creusot's
/// `hist_inv` does: `g` is reachable from `f` by calls, as far as the captures borrowed by the
/// closure can tell.
#[proc_macro]
pub fn hist_inv(input: TokenStream) -> TokenStream {
    expansion(pre_post::expand_hist_inv(input.into()))
}

/// `closure!(requires(..), ensures(..), |x: T| -> R { .. })` attaches an
/// explicit pre-/post-condition to a closure expression. Each clause is optional
/// (omitting one leaves that side inferred) and may be repeated (conjoined).
/// See [`mod@closure`].
#[proc_macro]
pub fn closure(input: TokenStream) -> TokenStream {
    expansion(closure::expand(input.into()))
}

/// Context-carrying counterpart of `closure!`, emitted by `#[thrust_macros::context]`. Not
/// intended to be written by hand: it takes a `fn` header carrying the threaded
/// generics/where clause, then the `closure!` specification (see [`mod@closure`]).
#[proc_macro]
pub fn _closure_with_context(input: TokenStream) -> TokenStream {
    expansion(closure::expand_with_context(input.into()))
}

/// Introduces a ghost value: proof-only data with no runtime representation.
///
/// ```ignore
/// let s = thrust_macros::ghost!(|s: Ghost<Seq<Int>>, x: i64| -> Seq<Int> { s.push(x) });
/// ```
///
/// The argument is a closure whose parameters name the live variables the ghost term
/// refers to (with their types) and whose return type is the logical type of the value.
/// See [`mod@ghost`].
#[proc_macro]
pub fn ghost(input: TokenStream) -> TokenStream {
    expansion(ghost::expand(input.into(), ghost::Form::Term))
}

/// Introduces a ghost value that is a witness of a formula, checking that one exists:
///
/// ```ignore
/// let ts = thrust_macros::choose!(|s: &Vec<u64>, w: u64| -> Seq<Int> { weight(*s, w) });
/// ```
///
/// The closure is that of [`ghost`], with a formula in place of the term: an `exists`, or a
/// call of a predicate whose body is one. The formula is checked where it is written, as by
/// `proof_assert!`, and the value satisfies the body of the `exists` from then on.
#[proc_macro]
pub fn choose(input: TokenStream) -> TokenStream {
    expansion(ghost::expand(input.into(), ghost::Form::Witness))
}

/// Context-carrying counterpart of `ghost!`, emitted by
/// `#[thrust_macros::context]`. Not intended to be written by hand:
/// it takes a `fn` header carrying the threaded generics/where clause whose
/// body is the ghost term closure (see [`ghost`]).
#[proc_macro]
pub fn _ghost_with_context(input: TokenStream) -> TokenStream {
    expansion(ghost::expand_with_context(input.into(), ghost::Form::Term))
}

/// Context-carrying counterpart of `choose!` (see [`_ghost_with_context`]).
#[proc_macro]
pub fn _choose_with_context(input: TokenStream) -> TokenStream {
    expansion(ghost::expand_with_context(
        input.into(),
        ghost::Form::Witness,
    ))
}

/// Makes the enclosing context available to the specifications written inside an
/// item. On an `impl`/`trait`, each method recovers the outer generics (and `Self`)
/// in its `requires`/`ensures`; on a function — including a method reached that way —
/// every `thrust_macros::invariant!(...)`, `partial_invariant!(...)` and `ghost!(...)` in the body
/// may refer to generic- and `Self`-typed variables that the standalone macros cannot
/// see. See [`mod@context`].
#[proc_macro_attribute]
pub fn context(_attr: TokenStream, item: TokenStream) -> TokenStream {
    context::expand(item)
}

/// Preprocesses a formula body (see [`mod@formula`]); not written by hand.
#[proc_macro]
pub fn formula(input: TokenStream) -> TokenStream {
    formula::expand(input.into()).into()
}

/// Declares a loop invariant inside a loop body:
///
/// ```ignore
/// fn f() {
///     while cond {
///         thrust_macros::invariant!(|x: i64| x >= 1);
///         ...
///     }
/// }
/// ```
///
/// The argument is a closure whose parameters name the live variables the
/// invariant refers to (with their types) and whose body is the invariant
/// predicate.
#[proc_macro]
pub fn invariant(input: TokenStream) -> TokenStream {
    expansion(invariant::expand(input.into(), Marker::Full))
}

/// Starts the body of a `for` loop that is to get no structural invariant: the loop is checked
/// against the invariants written and the facts Thrust infers, without the `inv(iter)` and
/// `produces(iter_old, produced, iter)` of `IteratorSpec` that it adds to a `for` loop by default.
/// [`mod@context`] reads it and removes it; anywhere else it is an error, as it has no effect.
///
/// ```ignore
/// for x in iter {
///     thrust_macros::no_structural_invariant!();
///     ...
/// }
/// ```
#[proc_macro]
pub fn no_structural_invariant(_input: TokenStream) -> TokenStream {
    quote::quote!(compile_error!(
        "`no_structural_invariant!()` must be the first statement of the body of a `for` loop in an item under `#[thrust_macros::context]`"
    ))
    .into()
}

/// Declares a partial loop invariant: the same closure as [`invariant`], whose
/// predicate is conjoined with the invariant Thrust infers at the loop head
/// instead of replacing it. The loop head is partial when any of its invariants is.
#[proc_macro]
pub fn partial_invariant(input: TokenStream) -> TokenStream {
    expansion(invariant::expand(input.into(), Marker::Partial))
}

/// Context-carrying counterpart of `invariant!`, emitted by
/// `#[thrust_macros::context]`. Not intended to be written by hand:
/// it takes a `fn` header carrying the threaded generics/where clause whose
/// body is the predicate closure (see [`invariant`]).
#[proc_macro]
pub fn _invariant_with_context(input: TokenStream) -> TokenStream {
    expansion(invariant::expand_with_context(input.into(), Marker::Full))
}

/// Context-carrying counterpart of `partial_invariant!` (see [`_invariant_with_context`]).
#[proc_macro]
pub fn _partial_invariant_with_context(input: TokenStream) -> TokenStream {
    expansion(invariant::expand_with_context(
        input.into(),
        Marker::Partial,
    ))
}

/// Checks a formula where it is written and assumes it for the rest of the path, as a cut:
///
/// ```ignore
/// thrust_macros::proof_assert!(|x: i64, y: i64| x <= y);
/// ```
///
/// The argument is a closure as for [`invariant`], whose parameters name the live variables
/// the formula refers to. It runs nothing.
#[proc_macro]
pub fn proof_assert(input: TokenStream) -> TokenStream {
    expansion(invariant::expand(input.into(), Marker::Assert))
}

/// Assumes a formula where it is written, without checking it: the rest of the path is verified
/// under it. Each use is trusted, warned about and listed by `THRUST_REPORT`'s `functions`.
/// The argument is a closure as for [`proof_assert`]. It runs nothing.
#[proc_macro]
pub fn assume(input: TokenStream) -> TokenStream {
    expansion(invariant::expand(input.into(), Marker::Assume))
}

/// A contract on a block, written as the function the block would be extracted into. The body
/// runs where it is written:
///
/// ```ignore
/// let n = thrust_macros::block_contract!(
///     |v: &mut Vec<i64>, i: usize| -> i64
///     requires(i < (*v).len()),
///     ensures(result == (*v)[i]),
///     { v[i] }
/// );
/// ```
///
/// The block is verified as if it were extracted into a function with the written signature and
/// contract, and its parameters have exactly the types of the outer variables of their names. A
/// parameter written `mut` may be changed by the body, and `ensures` names its final value as `x`
/// and its entry value as `old!(x)`; any other parameter keeps its value. `return`, `?` and a
/// `break` that leave the block are errors. The attributes written on the call
/// (`#[thrust::trusted]`, `#[thrust_macros::ensures(..)]`, ...) apply to the block as to a
/// function. See [`mod@block_contract`].
#[proc_macro]
pub fn block_contract(input: TokenStream) -> TokenStream {
    block_contract::expand(input)
}

/// Context-carrying counterpart of `proof_assert!` (see [`_invariant_with_context`]).
#[proc_macro]
pub fn _proof_assert_with_context(input: TokenStream) -> TokenStream {
    expansion(invariant::expand_with_context(input.into(), Marker::Assert))
}

/// Context-carrying counterpart of `assume!` (see [`_invariant_with_context`]).
#[proc_macro]
pub fn _assume_with_context(input: TokenStream) -> TokenStream {
    expansion(invariant::expand_with_context(input.into(), Marker::Assume))
}

/// Declares a predicate of the specification language. Its body is a Rust expression or a raw
/// SMT-LIB2 string. In a trait, `#[thrust_macros::predicate(derived)]` without a body declares a
/// predicate an impl may leave undefined: its meaning there is the least fixpoint of what the
/// impl's own bodies conclude of it (the trait's laws and contracts), which the solver infers.
/// `#[thrust_macros::predicate(inline)]` names a formula: each call in a specification stands for
/// the body at the call's arguments, so the query is the one with the body written out.
#[proc_macro_attribute]
pub fn predicate(attr: TokenStream, item: TokenStream) -> TokenStream {
    spec::expand_predicate(attr, item)
}

/// Declares a function callable in the term position of specifications: its body is a single
/// expression of the specification language. It may call itself, at its own type arguments,
/// when it carries a [`macro@variant`].
#[proc_macro_attribute]
pub fn logic(attr: TokenStream, item: TokenStream) -> TokenStream {
    spec::expand_logic(attr, item)
}

/// The termination measure of a recursive `#[logic]` function or `#[lemma]`: an integer
/// expression over its parameters that is non-negative and decreases at each recursive call
/// (`#[variant(k)]`).
#[proc_macro_attribute]
pub fn variant(attr: TokenStream, item: TokenStream) -> TokenStream {
    spec::expand_variant(attr, item)
}

/// Declares a lemma: a function whose `requires`/`ensures` are the statement and whose body,
/// verified like any other, is the proof. It terminates and changes nothing: it has no loop,
/// calls only other lemmas (without a cycle), itself under a [`macro@variant`], logic functions,
/// predicates and model operations, and takes no `&mut`.
#[proc_macro_attribute]
pub fn lemma(_attr: TokenStream, item: TokenStream) -> TokenStream {
    lemma::expand(item)
}

/// `use_lemma!(lemma(args))` uses a lemma in executable code: the analysis checks its precondition
/// and assumes its postcondition, and the program does not run it.
///
/// `use_lemma!(forall(|m: usize| lemma(a, m)))` uses it at every value of the closure's parameters:
/// the analysis assumes the lemma's contract there, `forall m. pre(a, m) ==> post(a, m)` with the
/// facts of `m`'s type, and checks nothing. Each argument is a parameter of the closure or an
/// expression that names none, evaluated before the use.
#[proc_macro]
pub fn use_lemma(input: TokenStream) -> TokenStream {
    expansion(lemma::expand_use_lemma(input.into()))
}

/// Context-carrying counterpart of `use_lemma!`, emitted by `#[thrust_macros::context]` for a use
/// whose arguments hold a `ghost!` or `choose!`. Not intended to be written by hand.
#[doc(hidden)]
#[proc_macro]
pub fn _use_lemma_with_context(input: TokenStream) -> TokenStream {
    expansion(lemma::expand_use_lemma_with_context(input.into()))
}

/// Marks a trait function as a law: its `requires`/`ensures` are assumed of every
/// implementation wherever the trait's predicates are used through a type parameter, and
/// each implementation proves them with an empty body.
#[proc_macro_attribute]
pub fn law(_attr: TokenStream, item: TokenStream) -> TokenStream {
    spec::expand_law(item)
}

/// Names the types of a function's argument-position `impl Trait` parameters, in order of
/// occurrence, for use in its `requires`/`ensures` (`#[impl_trait_names(D, F)]`). Placement
/// among the other specification attributes does not matter.
#[proc_macro_attribute]
pub fn impl_trait_names(attr: TokenStream, item: TokenStream) -> TokenStream {
    apit::expand_names(attr, item)
}

use thrust_spec_syntax::closure_clauses::own_attribute_name;

#[proc_macro_attribute]
pub fn requires(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_contract_attribute("requires", attr, item)
}

#[proc_macro_attribute]
pub fn ensures(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_contract_attribute("ensures", attr, item)
}

/// `#[thrust_macros::captures(x: T)]` on a closure expression: the `captures(..)` clause of
/// `closure!`, as an attribute (see [`mod@closure`]).
#[proc_macro_attribute]
pub fn captures(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_closure_attribute("captures", attr, item)
}

/// `#[thrust_macros::closure_hist_inv(..)]` on a closure expression: the `hist_inv(..)` clause of
/// `closure!`, as an attribute.
#[proc_macro_attribute]
pub fn closure_hist_inv(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_closure_attribute("closure_hist_inv", attr, item)
}

#[proc_macro_attribute]
pub fn _requires_ensures(attr: TokenStream, item: TokenStream) -> TokenStream {
    spec::expand_requires_ensures(attr, item)
}

/// Expands `requires` or `ensures`, the attribute `name`, by what it is written on.
fn expand_contract_attribute(name: &str, attr: TokenStream, item: TokenStream) -> TokenStream {
    match closure::parse_subject(item.clone()) {
        Ok(closure::Subject::Closure(closure)) => {
            expansion(closure::expand_attribute(name, attr.into(), closure))
        }
        Ok(closure::Subject::BlockContract(call)) => {
            block_contract::expand_attribute(name, attr, call)
        }
        Ok(closure::Subject::Other) => match syn::parse::<spec::FnItemWithSignature>(item) {
            Ok(func) => expansion(spec::expand_contract_attribute(name, attr.into(), func)),
            Err(e) => closure::error(
                &format!(
                    "`#[thrust_macros::{name}]` applies to a function, a closure expression or a \
                     `block_contract!`"
                ),
                Some(e),
            ),
        },
        Err(e) => e.to_compile_error().into(),
    }
}

/// Expands the attribute `name`, a clause only `closure!` has.
fn expand_closure_attribute(name: &str, attr: TokenStream, item: TokenStream) -> TokenStream {
    match closure::parse_subject(item) {
        Ok(closure::Subject::Closure(closure)) => {
            expansion(closure::expand_attribute(name, attr.into(), closure))
        }
        Ok(closure::Subject::BlockContract(_) | closure::Subject::Other) => closure::error(
            &format!("`#[thrust_macros::{name}]` applies to a closure expression"),
            None,
        ),
        Err(e) => e.to_compile_error().into(),
    }
}

/// The tokens `result` expands to, or its error as a `compile_error!`.
fn expansion(result: syn::Result<impl quote::ToTokens>) -> TokenStream {
    match result {
        Ok(expanded) => expanded.into_token_stream().into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// The error of an attribute with the item it is written on, which stays declared: its uses then
/// type-check and the error is the only one reported.
fn error_with_item(error: syn::Error, item: &impl quote::ToTokens) -> TokenStream {
    let error = error.to_compile_error();
    quote::quote!(#error #item).into()
}

/// An error where `tokens`, those of a formula macro outside `#[thrust_macros::context]`, need it.
fn check_outside_context(tokens: &TokenStream2) -> syn::Result<()> {
    let error = loop_label::outside_context_error(tokens)
        .or_else(|| scope_binders::outside_context_error(tokens));
    error.map_or(Ok(()), Err)
}

/// The parameters of a formula closure, whose types must be written; `message` is the error where
/// one is not.
fn typed_params(closure: &syn::ExprClosure, message: &str) -> syn::Result<Vec<syn::FnArg>> {
    closure
        .inputs
        .iter()
        .map(|param| match param {
            syn::Pat::Type(syn::PatType { pat, ty, .. }) => Ok(syn::parse_quote!(#pat: #ty)),
            _ => Err(syn::Error::new_spanned(param, message)),
        })
        .collect()
}

/// Reads the `#[thrust::_outer_context(..)]` attribute stamped onto methods by
/// `#[thrust_macros::context]` (and threaded into the formulas in their bodies),
/// returning the enclosing `impl`/`trait` header it carries, or `None` if absent.
fn extract_outer_context(attrs: &[syn::Attribute]) -> syn::Result<Option<FnOuterItem>> {
    let outer_context_path: syn::Path = syn::parse_quote!(thrust::_outer_context);
    let mut outer_context = None;
    for attr in attrs {
        if attr.path() != &outer_context_path {
            continue;
        }
        if outer_context.is_some() {
            return Err(syn::Error::new_spanned(
                attr,
                "multiple _outer_context attributes found; expected at most one",
            ));
        }
        outer_context = Some(attr.parse_args()?);
    }
    Ok(outer_context)
}

#[proc_macro_attribute]
pub fn param(attr: TokenStream, item: TokenStream) -> TokenStream {
    rty::expand(attr, item, rty::collect_param_annotations)
}

#[proc_macro_attribute]
pub fn ret(attr: TokenStream, item: TokenStream) -> TokenStream {
    rty::expand(attr, item, rty::collect_ret_annotations)
}

#[proc_macro_attribute]
pub fn sig(attr: TokenStream, item: TokenStream) -> TokenStream {
    rty::expand(attr, item, rty::collect_sig_annotations)
}

/// Reconstructs the effective type of a method receiver (`&self` -> `&Self`,
/// `&mut self` -> `&mut Self`, `self` -> `Self`, `self: T` -> `T`), mirroring
/// what syn 2's `Receiver::ty` used to provide directly.
fn receiver_type(receiver: &syn::Receiver) -> syn::Type {
    match &receiver.kind {
        syn::ReceiverKind::Typed(_, ty) => (**ty).clone(),
        syn::ReceiverKind::Reference(and_token, lifetime, mutability) => {
            syn::Type::Reference(syn::TypeReference {
                attrs: Vec::new(),
                and_token: *and_token,
                lifetime: lifetime.clone(),
                mutability: *mutability,
                elem: Box::new(syn::parse_quote!(Self)),
            })
        }
        syn::ReceiverKind::Value => syn::parse_quote!(Self),
        _ => unimplemented!("unknown syn::ReceiverKind variant"),
    }
}

/// `tokens` with the replacements `replace` makes, in every group too: at each position it is
/// given the tokens of the group and the index, and returns the tokens that replace the tokens
/// from there with how many it replaces, or `None` to keep the token (a group is then walked).
/// A replacement is not walked again.
fn map_tokens(
    tokens: TokenStream2,
    replace: &mut impl FnMut(&[TokenTree2], usize) -> Option<(TokenStream2, usize)>,
) -> TokenStream2 {
    let tokens: Vec<TokenTree2> = tokens.into_iter().collect();
    let mut mapped = TokenStream2::new();
    let mut i = 0;
    while i < tokens.len() {
        if let Some((replacement, replaced)) = replace(&tokens, i) {
            mapped.extend(replacement);
            i += replaced.max(1);
            continue;
        }
        match &tokens[i] {
            TokenTree2::Group(group) => {
                let mut inner =
                    proc_macro2::Group::new(group.delimiter(), map_tokens(group.stream(), replace));
                inner.set_span(group.span());
                mapped.extend([TokenTree2::Group(inner)]);
            }
            token => mapped.extend([token.clone()]),
        }
        i += 1;
    }
    mapped
}

/// `tokens` with each `self` that is a value renamed to `to`: not a path's `self::` or `::self`
/// (the module), nor a `self` after a single `.` (a field); a range's `..self` is the value. `self:` (a closure's parameter) and
/// `f: self` are the value.
fn rename_self_value(tokens: TokenStream2, to: &str) -> TokenStream2 {
    map_tokens(tokens, &mut |tokens, i| {
        let TokenTree2::Ident(ident) = &tokens[i] else {
            return None;
        };
        let path_sep_after =
            is_punct_at(tokens, Some(i + 1), ':') && is_punct_at(tokens, Some(i + 2), ':');
        if ident != "self" || path_sep_after || after_access(tokens, i) {
            return None;
        }
        Some((
            TokenStream2::from(TokenTree2::Ident(syn::Ident::new(to, ident.span()))),
            1,
        ))
    })
}

/// `tokens` with each `Self` replaced by `to`: `<to>::` before a path's rest, unless `to` is a
/// single identifier, which a path continues from as it is; `to` elsewhere.
fn replace_self_type(tokens: TokenStream2, to: &TokenStream2) -> TokenStream2 {
    let is_ident = matches!(
        to.clone().into_iter().collect::<Vec<_>>().as_slice(),
        [TokenTree2::Ident(_)]
    );
    map_tokens(tokens, &mut |tokens, i| match &tokens[i] {
        TokenTree2::Ident(ident) if ident == "Self" => {
            let before_path = is_punct_at(tokens, Some(i + 1), ':');
            let replaced = match before_path && !is_ident {
                true => quote::quote!(<#to>),
                false => to.clone(),
            };
            Some((replaced, 1))
        }
        _ => None,
    })
}

/// Whether the token at `i` of `tokens` is a punctuation `c`.
fn is_punct_at(tokens: &[TokenTree2], i: Option<usize>, c: char) -> bool {
    matches!(i.and_then(|i| tokens.get(i)), Some(TokenTree2::Punct(p)) if p.as_char() == c)
}

/// Whether the token at `i` of `tokens` follows a `.` or a `::`: a field, a method or a segment
/// after the first of a path. The `.` must not end a `..`, after which a range's end follows.
fn after_access(tokens: &[TokenTree2], i: usize) -> bool {
    let before = |back: usize| i.checked_sub(back);
    (is_punct_at(tokens, before(1), '.') && !is_punct_at(tokens, before(2), '.'))
        || (is_punct_at(tokens, before(1), ':') && is_punct_at(tokens, before(2), ':'))
}

fn tokens_contain_ident<T>(tokens: &TokenStream2, target: T) -> bool
where
    T: AsRef<str>,
{
    let target = target.as_ref();
    tokens.clone().into_iter().any(|tt| match tt {
        TokenTree2::Ident(ident) => ident == target,
        TokenTree2::Group(group) => tokens_contain_ident(&group.stream(), target),
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use super::{rename_self_value, replace_self_type};
    use proc_macro2::TokenStream as TokenStream2;

    fn tokens(text: &str) -> TokenStream2 {
        text.parse().unwrap()
    }

    #[test]
    fn rename_self_value_renames_values_only() {
        let cases = [
            ("self . x", "self_ . x"),
            ("self :: E :: A", "self :: E :: A"),
            ("crate :: m :: self", "crate :: m :: self"),
            ("0 .. self . len ()", "0 .. self_ . len ()"),
            ("f (self)", "f (self_)"),
            ("| self : u8 | self", "| self_ : u8 | self_"),
        ];
        for (input, expected) in cases {
            let renamed = rename_self_value(tokens(input), "self_");
            assert_eq!(renamed.to_string(), tokens(expected).to_string(), "{input}");
        }
    }

    #[test]
    fn replace_self_type_keeps_paths_well_formed() {
        let cases = [
            ("Self :: f", "S", "S :: f"),
            ("Self :: f", "Vec < u8 >", "< Vec < u8 > > :: f"),
            ("< Self as T > :: f", "S", "< S as T > :: f"),
            ("Self { x }", "S", "S { x }"),
        ];
        for (input, to, expected) in cases {
            let replaced = replace_self_type(tokens(input), &tokens(to));
            assert_eq!(
                replaced.to_string(),
                tokens(expected).to_string(),
                "{input} / {to}"
            );
        }
    }
}
