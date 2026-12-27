//! Supporting implementation for parsing Thrust annotations.

use rustc_ast::tokenstream::TokenStream;
use rustc_hir::def_id::DefId;
use rustc_hir::Attribute;
use rustc_middle::ty::TyCtxt;
use rustc_span::symbol::Symbol;

use crate::rty;

/// Defines one function per path of a Thrust item or attribute, each returning the path's
/// segments: `attr` paths are `thrust::<name>` (attributes), `def` paths are
/// `thrust::def::<name>` (items of the model, sequence, logic and marker library in std.rs).
macro_rules! thrust_paths {
    ($kind:ident, $names:ident; $($(#[$doc:meta])* $fn_name:ident = $segment:literal;)*) => {
        /// The names of the paths of this kind, the recognised `thrust::` attributes.
        pub const $names: &[&str] = &[$($segment),*];
        $(
            $(#[$doc])*
            pub fn $fn_name() -> thrust_paths!(@ty $kind) {
                thrust_paths!(@path $kind, $segment)
            }
        )*
    };
    (@ty attr) => { [Symbol; 2] };
    (@ty def) => { [Symbol; 3] };
    (@path attr, $segment:literal) => { [Symbol::intern("thrust"), Symbol::intern($segment)] };
    (@path def, $segment:literal) => {
        [Symbol::intern("thrust"), Symbol::intern("def"), Symbol::intern($segment)]
    };
}

thrust_paths! {
    attr, ATTR_NAMES;
    trusted_path = "trusted";
    sealed_path = "sealed";
    crate_types_only_path = "crate_types_only";
    opaque_path = "opaque";
    split_goals_path = "split_goals";
    reveal_path = "reveal";
    callable_path = "callable";
    extern_spec_fn_path = "extern_spec_fn";
    raw_command_path = "raw_command";
    predicate_path = "predicate";
    logic_path = "logic";
    lemma_path = "lemma";
    lemma_rec_path = "lemma_rec";
    lemma_variant_wrapper_path = "lemma_variant_wrapper";
    lemma_variant_obligation_path = "lemma_variant_obligation";
    lemma_variant_companion_path = "lemma_variant_companion";
    derived_path = "derived";
    /// `#[thrust::inline]` on a predicate: a call in a formula is replaced by its body.
    inline_path = "inline";
    law_path = "law";
    unreachable_path = "unreachable";
    /// `#[thrust::extracted_block]` on the function a `block_contract!` block is copied into.
    extracted_block_path = "extracted_block";
    formula_fn_path = "formula_fn";
    variant_path_path = "variant_path";
    requires_path_path = "requires_path";
    ensures_path_path = "ensures_path";
    refinement_path_path = "refinement_path";
    hist_inv_path_path = "hist_inv_path";
    /// `#[thrust::open_inv]` on a parameter: its type invariant is neither assumed at entry nor, for a
    /// `&mut`, required of its final value (Creusot's `#[creusot::open_inv]`).
    open_inv_path = "open_inv";
    /// `#[thrust::open_inv_result]` on a function: its result's type invariant is not ensured
    /// (Creusot's `#[open_inv_result]`).
    open_inv_result_path = "open_inv_result";
    closure_upvars_path = "closure_upvars";
}

thrust_paths! {
    def, DEF_NAMES;
    type_invariant_path = "type_invariant";
    model_ty_path = "model_ty";
    int_model_path = "int_model";
    uint_model_path = "uint_model";
    int_n_model_path = "int_n_model";
    uint_n_model_path = "uint_n_model";
    bit_vec_model_path = "bit_vec_model";
    bit_vec_from_int_path = "bit_vec_from_int";
    bit_vec_to_int_path = "bit_vec_to_int";
    mut_model_path = "mut_model";
    final_model_path = "final_model";
    box_model_path = "box_model";
    shared_model_path = "shared_model";
    array_model_path = "array_model";
    closure_model_path = "closure_model";
    iterator_spec_path = "iterator_spec";
    partial_ord_spec_path = "partial_ord_spec";
    model_eq_path = "model_eq";
    no_model_path = "no_model";
    /// `#[thrust::def::model_operation]` on a function of `std.rs` that only specifications use, an
    /// operation on models (`Int + Int`, `Mut::new`): it is neither typed nor run.
    model_operation_path = "model_operation";
    dyn_model_path = "dyn_model";
    ghost_model_path = "ghost_model";
    mut_model_new_path = "mut_new";
    box_model_new_path = "box_new";
    array_model_store_path = "array_store";
    array_model_from_fn_path = "array_from_fn";
    seq_model_path = "seq_model";
    seq_empty_path = "seq_empty";
    int_to_int_n_path = "int_to_int_n";
    proof_branch_path = "proof_branch";
    lemma_forall_marker_path = "lemma_forall_marker";
    int_lit_path = "int_lit";
    int_n_to_int_path = "int_n_to_int";
    uint_to_uint_n_path = "uint_to_uint_n";
    uint_n_to_uint_path = "uint_n_to_uint";
    seq_singleton_path = "seq_singleton";
    seq_len_path = "seq_len";
    seq_push_path = "seq_push";
    seq_store_path = "seq_store";
    seq_subsequence_path = "seq_subsequence";
    seq_concat_path = "seq_concat";
    exists_path = "exists";
    forall_path = "forall";
    implies_path = "implies";
    log_eq_args_path = "log_eq_args";
    log_eq_path = "log_eq";
    invariant_marker_path = "invariant_marker";
    partial_invariant_marker_path = "partial_invariant_marker";
    for_loop_history_marker_path = "for_loop_history_marker";
    for_loop_history_path = "for_loop_history";
    for_loop_iter_old_marker_path = "for_loop_iter_old_marker";
    for_loop_iter_old_path = "for_loop_iter_old";
    for_loop_produced_marker_path = "for_loop_produced_marker";
    for_loop_produced_path = "for_loop_produced";
    for_loop_produced_push_marker_path = "for_loop_produced_push_marker";
    for_loop_produced_push_path = "for_loop_produced_push";
    assert_marker_path = "assert_marker";
    assume_marker_path = "assume_marker";
    /// `#[thrust::def::block_contract_branch]` on `thrust_models::__block_contract_branch`.
    block_contract_branch_path = "block_contract_branch";
    choose_marker_path = "choose_marker";
    witness_path = "witness";
    ghost_marker_path = "ghost_marker";
    fn_param_wrapper_path = "fn_param_wrapper";
    fn_param_at_entry_path = "fn_param_at_entry";
    closure_precondition_path = "closure_precondition";
    closure_postcondition_path = "closure_postcondition";
    closure_hist_inv_path = "closure_hist_inv";
    lock_invariant_path = "lock_invariant";
    written_lock_invariant_path = "written_lock_invariant";
    mutex_new_at_path = "mutex_new_at";
    lock_guard_model_path = "lock_guard_model";
}

/// The `thrust::` attributes the macros stamp on items for each other, which no `*_path` function
/// reads.
const INTERNAL_ATTR_NAMES: &[&str] = &["_outer_context", "_impl_trait_names"];

/// Errors on each attribute `thrust::<name>` that is not one Thrust reads: rustc accepts any name
/// under a registered tool, so a removed attribute or a typo would be ignored.
pub fn check_attribute_names(tcx: TyCtxt<'_>) {
    let known = |path: &[Symbol]| match path.iter().map(|s| s.as_str()).collect::<Vec<_>>()[..] {
        ["thrust", "def", name] => DEF_NAMES.contains(&name),
        ["thrust", name] => ATTR_NAMES.contains(&name) || INTERNAL_ATTR_NAMES.contains(&name),
        _ => false,
    };
    for owner in tcx.hir_crate(()).owners.iter() {
        let Some(owner) = owner.as_owner() else {
            continue;
        };
        for attr in owner.attrs.map.values().flat_map(|attrs| attrs.iter()) {
            let path = attr.path();
            if path.first().is_some_and(|s| s.as_str() == "thrust") && !known(&path) {
                let shown = path
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                tcx.dcx()
                    .span_err(attr.span(), format!("unrecognized attribute `{shown}`"));
            }
        }
    }
}

pub fn extract_annot_tokens(attr: Attribute) -> TokenStream {
    let Attribute::Unparsed(item) = attr else {
        panic!("invalid attribute: expected unparsed");
    };
    let rustc_hir::AttrArgs::Delimited(d) = item.args else {
        panic!("invalid attribute: expected delimited args");
    };
    d.tokens
}

/// Parses a [`rty::TypePosition`] from the tokens of a
/// `#[thrust::refinement_path(..)]` attribute.
///
/// Tokens are comma-separated [`rty::TypePositionStep`]s, each encoded as
/// `result` (→ `Return`), `$i` (→ `Param(i)`), or a bare integer `i` (→
/// `TypeArg(i)`).
pub fn parse_type_position(ts: &TokenStream) -> rty::TypePosition {
    use rustc_ast::token::{LitKind, TokenKind};
    use rustc_ast::tokenstream::TokenTree;

    let parse_int = |lit: &rustc_ast::token::Lit| -> usize {
        assert_eq!(
            lit.kind,
            LitKind::Integer,
            "expected an integer in type position"
        );
        lit.symbol
            .as_str()
            .parse()
            .expect("invalid integer in type position")
    };

    let mut steps = Vec::new();
    let mut iter = ts.iter();
    while let Some(tt) = iter.next() {
        let TokenTree::Token(t, _) = tt else {
            panic!("unexpected token tree in type position");
        };
        match &t.kind {
            TokenKind::Comma => {}
            TokenKind::Ident(sym, _) if sym.as_str() == "result" => {
                steps.push(rty::TypePositionStep::Return);
            }
            TokenKind::Dollar => {
                let i = match iter.next() {
                    Some(TokenTree::Token(t, _)) => match &t.kind {
                        TokenKind::Literal(lit) => parse_int(lit),
                        _ => panic!("expected integer after `$` in type position: {:?}", t),
                    },
                    _ => panic!("expected integer after `$` in type position"),
                };
                steps.push(rty::TypePositionStep::Param(rty::FunctionParamIdx::from(i)));
            }
            TokenKind::Literal(lit) => {
                steps.push(rty::TypePositionStep::TypeArg(parse_int(lit)));
            }
            _ => panic!("unexpected token in type position: {:?}", t),
        }
    }

    rty::TypePosition::new(steps)
}

/// The paths a `#[thrust::reveal(a::b::f, ..)]` names, each as its segments; `None` for the bare
/// `#[thrust::reveal]`, and `Err` with a message for any other form (`= ..`, brackets or braces) or
/// for tokens that are not comma-separated paths (a leading or trailing `::` included).
pub fn reveal_paths(attr: &Attribute) -> Result<Option<Vec<Vec<Symbol>>>, String> {
    use rustc_ast::token::{Delimiter, TokenKind};
    use rustc_ast::tokenstream::TokenTree;

    let form = "`#[thrust::reveal]` is bare or takes paths in parentheses, separated by commas: `#[thrust::reveal(path::to::f, ..)]`";
    let Attribute::Unparsed(item) = attr else {
        return Ok(None);
    };
    let d = match &item.args {
        rustc_hir::AttrArgs::Empty => return Ok(None),
        rustc_hir::AttrArgs::Delimited(d) if d.delim == Delimiter::Parenthesis => d,
        _ => return Err(form.to_owned()),
    };
    let mut paths: Vec<Vec<Symbol>> = vec![Vec::new()];
    // Whether the next token must be a segment: at the start of a path and after `::`.
    let mut want_segment = true;
    for tree in d.tokens.iter() {
        let TokenTree::Token(token, _) = tree else {
            return Err(form.to_owned());
        };
        match (token.kind, want_segment) {
            (TokenKind::Ident(name, _), true) => {
                paths.last_mut().unwrap().push(name);
                want_segment = false;
            }
            (TokenKind::PathSep, false) => want_segment = true,
            (TokenKind::Comma, false) => {
                paths.push(Vec::new());
                want_segment = true;
            }
            _ => return Err(form.to_owned()),
        }
    }
    if want_segment && !paths.last().unwrap().is_empty() {
        return Err(form.to_owned());
    }
    paths.retain(|p| !p.is_empty());
    if paths.is_empty() {
        return Err("`#[thrust::reveal(..)]` names no function; write `#[thrust::reveal]` for the opaque functions of the module".to_owned());
    }
    Ok(Some(paths))
}

/// Whether `def_id` carries the attribute at `path` (one of the `*_path` functions above).
pub fn has_thrust_attr(tcx: TyCtxt<'_>, def_id: DefId, path: &[Symbol]) -> bool {
    tcx.get_attrs_by_path(def_id, path).next().is_some()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    /// [`super::ATTR_NAMES`], [`super::DEF_NAMES`] and [`super::INTERNAL_ATTR_NAMES`] list every
    /// `thrust::` attribute the sources, `thrust-macros` and `std.rs` write, so a new one cannot be
    /// forgotten and reported as unrecognized.
    #[test]
    fn attribute_names_list_every_attribute_written() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let this_file = root.join("src/analyze/annot.rs");
        let mut files = vec![root.join("std.rs"), root.join("std_try.rs")];
        let mut dirs = vec![root.join("src"), root.join("thrust-macros/src")];
        while let Some(dir) = dirs.pop() {
            for path in std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()) {
                if path.is_dir() {
                    dirs.push(path);
                } else if path != this_file {
                    files.push(path);
                }
            }
        }
        let known: BTreeSet<String> = super::ATTR_NAMES
            .iter()
            .chain(super::INTERNAL_ATTR_NAMES)
            .map(|n| n.to_string())
            .chain(super::DEF_NAMES.iter().map(|n| format!("def::{n}")))
            .collect();
        let mut missing = BTreeSet::new();
        for file in files {
            let text = std::fs::read_to_string(&file).unwrap();
            for marker in ["#[thrust::", "parse_quote!(thrust::"] {
                for (at, _) in text.match_indices(marker) {
                    let rest = &text[at + marker.len()..];
                    let end = rest
                        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':'))
                        .unwrap_or(rest.len());
                    let name = &rest[..end];
                    if !known.contains(name) {
                        missing.insert(name.to_string());
                    }
                }
            }
        }
        assert!(
            missing.is_empty(),
            "attributes missing from the lists: {missing:?}"
        );
    }
}
