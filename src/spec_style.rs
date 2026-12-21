//! Style lints over the specifications, allowed by default: `#![warn(thrust::<name>)]` or
//! `-W thrust::<name>` enables one (README, "Specification style").
//!
//! A specification is the body of a function marked `#[thrust::formula_fn]`, `#[thrust::predicate]`
//! or `#[thrust::logic]`, which the annotation macros generate for every formula. Only the parts
//! written in the program's own source are linted: a span from a macro's expansion or in the
//! injected `std.rs` is skipped, as clippy's `nonminimal_bool` skips expansions.

use std::collections::{BTreeMap, HashMap};

use rustc_errors::{Applicability, SuggestionStyle};
use rustc_hir::def::{DefKind, Res};
use rustc_hir::intravisit::{self, FnKind, Visitor};
use rustc_hir::{BinOpKind, Expr, ExprKind, HirId, Node, UnOp};
use rustc_lint::{LateContext, LateLintPass, LintContext, LintStore};
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::{LocalDefId, LocalModDefId};
use rustc_span::hygiene::{ExpnData, ExpnId, ExpnKind, MacroKind};
use rustc_span::{BytePos, FileName, InnerSpan, Pos, Span};

use thrust_spec_syntax::findings::{negated_implications, Implication};

use crate::analyze::annot;

rustc_session::declare_tool_lint! {
    /// `!a || b` in a specification, which reads as `a ==> b`.
    pub thrust::NEGATED_IMPLICATION,
    Allow,
    "a negated disjunct that is an implication"
}

rustc_session::declare_tool_lint! {
    /// Two adjacent conjuncts bounding one operand, written otherwise than `lo <= x && x < hi`.
    pub thrust::NONCANONICAL_BOUNDS,
    Allow,
    "a pair of bounds not written as `lo <= x && x < hi`"
}

rustc_session::declare_tool_lint! {
    /// A sub-formula of at least [`REPEATED_MIN_TOKENS`] tokens written at least
    /// [`REPEATED_MIN_SITES`] times in the crate, which a predicate could name.
    pub thrust::REPEATED_FORMULA,
    Allow,
    "a long sub-formula written several times"
}

rustc_session::declare_tool_lint! {
    /// A module-qualified path, in a formula or naming an annotation macro, written in one
    /// module's specifications at least [`QUALIFIED_MIN_USES`] times, which a `use` could
    /// shorten.
    pub thrust::QUALIFIED_PATH,
    Allow,
    "a module-qualified path written in a module's specifications"
}

/// The thresholds are fixed, so that the lints report the same sites everywhere (in normal use
/// and in CI). `thrust::repeated_formula` reports a sub-formula of at least this many tokens
/// (about one line of a specification) ...
pub const REPEATED_MIN_TOKENS: usize = 20;
/// ... written at least this many times (two copies are a coincidence, three are a pattern).
pub const REPEATED_MIN_SITES: usize = 3;
/// `thrust::qualified_path` reports a module-qualified path written at least this many times in
/// a module's specifications: once, since one `use` per module and path is the style the lint
/// asks for however often the path is written.
pub const QUALIFIED_MIN_USES: usize = 1;

/// Registers the lints and their pass with the driver's lint store.
pub fn register(store: &mut LintStore) {
    store.register_lints(&[
        NEGATED_IMPLICATION,
        NONCANONICAL_BOUNDS,
        REPEATED_FORMULA,
        QUALIFIED_PATH,
    ]);
    store.register_late_pass(|_| {
        Box::new(SpecStyle {
            ..SpecStyle::default()
        })
    });
}

#[derive(Default)]
struct SpecStyle {
    /// The sites of each sub-formula, by its tokens, with the module each is written in.
    formulas: HashMap<Vec<String>, Vec<(Span, LocalModDefId)>>,
    /// The sites of each module-qualified path, by module and path.
    paths: HashMap<(LocalModDefId, String), Vec<Span>>,
    /// The specifications, each with the source it is written in.
    specs: Vec<WrittenSpec>,
}

/// A specification item and the source text it stands for: the attribute or macro call that
/// generated it, or the body of a predicate or logic function. The judgement of how it is written
/// is made on that text by `thrust_spec_syntax::findings`; HIR only says what is a specification,
/// where it stands in the lint levels and whether it is the program's own.
struct WrittenSpec {
    hir_id: HirId,
    item: SpecItem,
    sites: Vec<Span>,
}

rustc_session::impl_lint_pass!(SpecStyle => [
    NEGATED_IMPLICATION,
    NONCANONICAL_BOUNDS,
    REPEATED_FORMULA,
    QUALIFIED_PATH
]);

impl<'tcx> LateLintPass<'tcx> for SpecStyle {
    fn check_fn(
        &mut self,
        cx: &LateContext<'tcx>,
        _kind: FnKind<'tcx>,
        decl: &'tcx rustc_hir::FnDecl<'tcx>,
        body: &'tcx rustc_hir::Body<'tcx>,
        _span: Span,
        def_id: LocalDefId,
    ) {
        let Some(item) = SpecItem::of(cx.tcx, def_id) else {
            return;
        };
        let mut visitor = SpecVisitor {
            cx,
            module: cx.tcx.parent_module_from_def_id(def_id),
            style: self,
            written: None,
        };
        visitor.record_macro_paths(def_id);
        if let Some(generics) = cx.tcx.hir_get_generics(def_id) {
            visitor.visit_generics(generics);
        }
        visitor.visit_fn_decl(decl);
        visitor.visit_body(body);
        // Where a `context` rewrote the specification (an `invariant!` in a method) no call site
        // is written, and the source the body's expressions stand for is all there is.
        let mut sites = annotation_call_sites(cx.tcx, def_id);
        sites.extend(visitor.written);
        sites.push(body.value.span);
        let hir_id = cx.tcx.local_def_id_to_hir_id(def_id);
        let sites = sites.into_iter().filter(|s| is_written(cx, *s)).collect();
        self.specs.push(WrittenSpec {
            hir_id,
            item,
            sites,
        });
    }

    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        self.report_negated_implications(cx);
        self.report_repeated_formulas(cx);
        self.report_qualified_paths(cx);
    }
}

impl SpecStyle {
    /// The implications the specifications write as negated disjunctions. Each is found in the
    /// source of the file it stands in and belongs to the specification whose source is the
    /// narrowest that holds it (a `context` call site holds several), whose lint level applies.
    fn report_negated_implications(&mut self, cx: &LateContext<'_>) {
        let source_map = cx.sess().source_map();
        let mut by_file: HashMap<BytePos, Vec<Implication>> = HashMap::new();
        // Where each implication is, by file and bytes: the narrowest site that holds it.
        let mut owned: BTreeMap<(BytePos, usize, usize), (u32, usize)> = BTreeMap::new();
        for (index, spec) in self.specs.iter().enumerate() {
            for site in &spec.sites {
                let file = source_map.lookup_source_file(site.lo());
                let implications = by_file.entry(file.start_pos).or_insert_with(|| {
                    let src = file.src.as_deref().map_or("", String::as_str);
                    negated_implications(src).unwrap_or_default()
                });
                let offset = |pos: BytePos| (pos - file.start_pos).to_usize();
                let (lo, hi) = (offset(site.lo()), offset(site.hi()));
                let width = (hi - lo) as u32;
                for found in implications
                    .iter()
                    .filter(|i| lo <= i.replace.start && i.replace.end <= hi)
                {
                    let key = (file.start_pos, found.replace.start, found.replace.end);
                    let narrower = owned.get(&key).is_none_or(|(w, _)| width < *w);
                    if narrower {
                        owned.insert(key, (width, index));
                    }
                }
            }
        }
        for ((start_pos, lo, hi), (_, index)) in owned {
            let found = by_file[&start_pos]
                .iter()
                .find(|i| i.replace == (lo..hi))
                .expect("an owned implication was found in its file");
            let span = Span::with_root_ctxt(
                start_pos + BytePos::from_usize(lo),
                start_pos + BytePos::from_usize(hi),
            );
            let spec = &self.specs[index];
            let (suggestion, applicability) = match spec.item {
                SpecItem::Formula => (found.formula(), Applicability::MachineApplicable),
                SpecItem::ItemBody => (found.call(), Applicability::MaybeIncorrect),
            };
            cx.tcx
                .node_span_lint(NEGATED_IMPLICATION, spec.hir_id, span, |diag| {
                    diag.primary_message("a negated disjunct written as an implication");
                    let help = match spec.item {
                        SpecItem::Formula => format!("write `{suggestion}`"),
                        SpecItem::ItemBody => format!(
                            "a predicate or logic body cannot use `==>`; write `{suggestion}` with `thrust_models::implies`"
                        ),
                    };
                    diag.span_suggestion_with_style(
                        span,
                        help,
                        suggestion,
                        applicability,
                        SuggestionStyle::HideCodeInline,
                    );
                });
        }
    }

    fn report_repeated_formulas(&mut self, cx: &LateContext<'_>) {
        let mut groups: Vec<(usize, Vec<(Span, LocalModDefId)>)> =
            std::mem::take(&mut self.formulas)
                .into_iter()
                .filter_map(|(key, mut sites)| {
                    sites.sort_by_key(|(span, _)| *span);
                    sites.dedup_by_key(|(span, _)| *span);
                    (sites.len() >= REPEATED_MIN_SITES).then_some((key.len(), sites))
                })
                .collect();
        // Longest first; a group all of whose sites lie inside reported ones is a part of them.
        groups.sort_by(|a, b| {
            let spans = |sites: &Vec<(Span, LocalModDefId)>| {
                sites.iter().map(|(span, _)| *span).collect::<Vec<_>>()
            };
            b.0.cmp(&a.0).then_with(|| spans(&a.1).cmp(&spans(&b.1)))
        });
        let mut reported: Vec<Span> = vec![];
        for (tokens, sites) in groups {
            let covered = |(site, _): &(Span, _)| reported.iter().any(|r| r.contains(*site));
            if sites.iter().all(covered) {
                continue;
            }
            // The level is that of the module the first site is written in, as for
            // `QUALIFIED_PATH`; `cx.span_lint` here would take the crate's.
            let (first, module) = sites[0];
            let hir_id = cx.tcx.local_def_id_to_hir_id(module.to_local_def_id());
            cx.tcx
                .node_span_lint(REPEATED_FORMULA, hir_id, first, |diag| {
                    diag.primary_message(format!(
                        "this formula of {tokens} tokens is written {} times",
                        sites.len()
                    ));
                    for (site, _) in &sites[1..] {
                        diag.span_note(*site, "also written here");
                    }
                    diag.help("name it with a `#[thrust_macros::predicate]` or `logic` function");
                });
            reported.extend(sites.iter().map(|(site, _)| *site));
        }
    }

    fn report_qualified_paths(&mut self, cx: &LateContext<'_>) {
        let mut paths: Vec<_> = std::mem::take(&mut self.paths)
            .into_iter()
            .map(|((module, path), sites)| (distinct_sites(sites), module, path))
            .filter(|(sites, _, _)| sites.len() >= QUALIFIED_MIN_USES)
            .collect();
        paths.sort_by_key(|(sites, _, _)| sites[0]);
        for (sites, module, path) in paths {
            let hir_id = cx.tcx.local_def_id_to_hir_id(module.to_local_def_id());
            cx.tcx
                .node_span_lint(QUALIFIED_PATH, hir_id, sites[0], |diag| {
                    let times = match sites.len() {
                        1 => "once".to_owned(),
                        n => format!("{n} times"),
                    };
                    diag.primary_message(format!(
                        "`{path}` is written {times} in this module's specifications"
                    ));
                    diag.help(format!("import it with `use {path};`"));
                });
        }
    }
}

fn distinct_sites(mut sites: Vec<Span>) -> Vec<Span> {
    sites.sort();
    sites.dedup();
    sites
}

/// How a specification body was written: through a formula macro, where `==>` is available, or
/// as the body of a predicate or logic function, which rustc parses before the macro sees it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SpecItem {
    Formula,
    ItemBody,
}

impl SpecItem {
    fn of(tcx: TyCtxt<'_>, def_id: LocalDefId) -> Option<Self> {
        let def_id = def_id.to_def_id();
        let marked = |path: &[rustc_span::Symbol]| annot::has_thrust_attr(tcx, def_id, path);
        let written_item = (marked(&annot::predicate_path()) || marked(&annot::logic_path()))
            && tcx
                .def_ident_span(def_id)
                .is_some_and(|span| !span.from_expansion());
        if written_item {
            return Some(SpecItem::ItemBody);
        }
        marked(&annot::formula_fn_path()).then_some(SpecItem::Formula)
    }
}

/// Whether `span` is text the program's own source holds.
fn is_written(cx: &LateContext<'_>, span: Span) -> bool {
    if span.from_expansion() || span.is_empty() {
        return false;
    }
    let file = cx.sess().source_map().lookup_source_file(span.lo());
    !matches!(&file.name, FileName::Custom(name) if name == crate::INJECTED_STD_FILE_NAME)
}

struct SpecVisitor<'a, 'tcx> {
    cx: &'a LateContext<'tcx>,
    module: LocalModDefId,
    style: &'a mut SpecStyle,
    /// The smallest span that holds every expression of the body written in the source.
    written: Option<Span>,
}

impl<'tcx> Visitor<'tcx> for SpecVisitor<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.cx.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if self.written(expr.span) {
            self.written = Some(self.written.map_or(expr.span, |w| w.to(expr.span)));
        }
        self.check_bounds(expr);
        self.record_formula(expr);
        intravisit::walk_expr(self, expr);
    }

    fn visit_path(&mut self, path: &rustc_hir::Path<'tcx>, _id: HirId) {
        self.record_path(path);
        intravisit::walk_path(self, path);
    }
}

impl<'tcx> SpecVisitor<'_, 'tcx> {
    /// Whether `span` is text the program's own source holds.
    fn written(&self, span: Span) -> bool {
        is_written(self.cx, span)
    }

    fn snippet(&self, span: Span) -> Option<String> {
        if !self.written(span) {
            return None;
        }
        self.cx.sess().source_map().span_to_snippet(span).ok()
    }

    /// Where `expr` is written. A formula macro puts its own parentheses around a formula
    /// (`(#requires) && (#expr)`), whose span then stands for the formula's in HIR; a binary
    /// formula is found again from its operands. An `a == b`, which a formula macro rewrites into
    /// a call written at the `==` (`log_eq_args(&(a), &(b)).log_eq()`), spans its operands.
    fn source_span(&self, expr: &Expr<'_>) -> Option<Span> {
        if let Some((l, r)) = rewritten_equality(expr) {
            let (l, r) = (self.source_span(l)?, self.source_span(r)?);
            // The rewritten call stands at the `==` it replaces, between the operands.
            if l.hi() <= expr.span.lo() && expr.span.hi() <= r.lo() {
                return Some(l.to(r));
            }
        }
        let operands = match expr.kind {
            ExprKind::Binary(_, l, r) => self
                .source_span(l)
                .zip(self.source_span(r))
                .map(|(l, r)| l.to(r)),
            // Only the macros' `&&` join is rebuilt; other generated expressions are not linted.
            _ => None,
        };
        let own = self.written(expr.span).then_some(expr.span);
        match (own, operands) {
            // An operand rewritten at its `==` cuts an operator's own span short there.
            (Some(own), Some(operands)) if !own.contains(operands) => Some(operands),
            (Some(own), _) => Some(own),
            (None, operands) => operands,
        }
    }

    /// The span of `exprs` written one after another, separated by `op` alone.
    fn chain_span(&self, exprs: &[&Expr<'_>], op: &str) -> Option<Span> {
        let spans: Vec<Span> = exprs
            .iter()
            .map(|e| self.source_span(e))
            .collect::<Option<_>>()?;
        for pair in spans.windows(2) {
            let between = self
                .cx
                .sess()
                .source_map()
                .span_to_snippet(pair[0].between(pair[1]));
            if between.ok()?.trim() != op {
                return None;
            }
        }
        Some(spans[0].to(spans[spans.len() - 1]))
    }

    /// The operands of a left-nested chain of `kind`, in order. An operand written in
    /// parentheses of its own, `a || (b || c)`, is one operand.
    fn flatten<'e>(&self, expr: &'e Expr<'tcx>, kind: BinOpKind) -> Vec<&'e Expr<'tcx>> {
        let mut operands = vec![];
        self.collect_operands(expr, kind, &mut operands);
        operands
    }

    fn collect_operands<'e>(
        &self,
        expr: &'e Expr<'tcx>,
        kind: BinOpKind,
        operands: &mut Vec<&'e Expr<'tcx>>,
    ) {
        let ExprKind::Binary(op, l, r) = expr.kind else {
            operands.push(expr);
            return;
        };
        if op.node != kind {
            operands.push(expr);
            return;
        }
        for operand in [l, r] {
            match self.parenthesized(operand) {
                true => operands.push(operand),
                false => self.collect_operands(operand, kind, operands),
            }
        }
    }

    /// Whether `expr` is written in parentheses of its own, which HIR keeps only in its span.
    fn parenthesized(&self, expr: &Expr<'_>) -> bool {
        self.snippet(expr.span)
            .is_some_and(|text| is_parenthesized(&text))
    }

    /// Whether `expr` is an operand of a chain of `kind` that [`Self::flatten`] goes into.
    fn inside_chain(&self, expr: &Expr<'_>, kind: BinOpKind) -> bool {
        !self.parenthesized(expr) && self.parent_expr(expr).is_some_and(|p| is_binary(p, kind))
    }

    fn parent_expr(&self, expr: &Expr<'_>) -> Option<&'tcx Expr<'tcx>> {
        match self.cx.tcx.parent_hir_node(expr.hir_id) {
            Node::Expr(parent) => Some(parent),
            // Any other parent (a statement, a block, an item) ends an operator chain.
            _ => None,
        }
    }

    /// In a maximal `&&` chain, two adjacent comparisons that bound one operand, `lo <= x` and
    /// `x < hi` in either order and direction, are written `lo <= x && x < hi`.
    fn check_bounds(&mut self, expr: &'tcx Expr<'tcx>) {
        if !is_binary(expr, BinOpKind::And) || self.inside_chain(expr, BinOpKind::And) {
            return;
        }
        let conjuncts = self.flatten(expr, BinOpKind::And);
        let mut i = 0;
        while i + 1 < conjuncts.len() {
            let (first, second) = (conjuncts[i], conjuncts[i + 1]);
            let pair = self.chain_span(&[first, second], "&&");
            match pair.and_then(|span| Some((span, self.bound_pair(span, first, second)?))) {
                Some((span, canonical)) => {
                    self.cx.span_lint(NONCANONICAL_BOUNDS, span, |diag| {
                        diag.primary_message("bounds not written as `lo <= x && x < hi`");
                        diag.span_suggestion_with_style(
                            span,
                            format!("write `{canonical}`"),
                            canonical,
                            Applicability::MachineApplicable,
                            SuggestionStyle::HideCodeInline,
                        );
                    });
                    i += 2;
                }
                None => i += 1,
            }
        }
    }

    /// The canonical text of `first && second` when they bound one operand and are written
    /// otherwise.
    fn bound_pair(&self, span: Span, first: &Expr<'_>, second: &Expr<'_>) -> Option<String> {
        let a = self.comparison(first)?;
        let b = self.comparison(second)?;
        let (lower, upper) = if squash(&a.greater) == squash(&b.less) {
            (a, b)
        } else if squash(&b.greater) == squash(&a.less) {
            (b, a)
        } else {
            return None;
        };
        // Two variable bounds, as in `b > a && a >= 0 && 3 < a`, may be a chain of facts rather
        // than a range of one operand; such a pair is left as written.
        if !lower.less_constant && !upper.greater_constant {
            return None;
        }
        let canonical = format!(
            "{} {} {} && {} {} {}",
            lower.less, lower.op, lower.greater, upper.less, upper.op, upper.greater
        );
        let written = self.snippet(span)?;
        (squash(&written) != squash(&canonical)).then_some(canonical)
    }

    /// `expr` as `less op greater` with `op` one of `<` and `<=`.
    fn comparison(&self, expr: &Expr<'_>) -> Option<Comparison> {
        let ExprKind::Binary(op, l, r) = expr.kind else {
            return None;
        };
        // The operands' spans and the operator make up the comparison's text.
        if self.chain_span(&[l, r], op.node.as_str())? != self.source_span(expr)? {
            return None;
        }
        let (less, greater, op) = match op.node {
            BinOpKind::Lt => (l, r, "<"),
            BinOpKind::Le => (l, r, "<="),
            BinOpKind::Gt => (r, l, "<"),
            BinOpKind::Ge => (r, l, "<="),
            _ => return None,
        };
        let less_text = self.snippet(less.span)?;
        let greater_text = self.snippet(greater.span)?;
        // The canonical form can put either operand left of `<`, where `x as T < hi` reads as
        // generic arguments, and next to `&&`, which a closure body would take in.
        let unsafe_operand = |e: &Expr<'_>, text: &str| {
            matches!(e.kind, ExprKind::Cast(..) | ExprKind::Closure(_)) && !is_parenthesized(text)
        };
        if unsafe_operand(less, &less_text) || unsafe_operand(greater, &greater_text) {
            return None;
        }
        Some(Comparison {
            less: less_text,
            less_constant: self.is_constant(less),
            op,
            greater: greater_text,
            greater_constant: self.is_constant(greater),
        })
    }

    /// Whether `expr` is a literal, a negated literal or a named constant.
    fn is_constant(&self, expr: &Expr<'_>) -> bool {
        match expr.kind {
            ExprKind::Lit(_) => true,
            ExprKind::Unary(UnOp::Neg, inner) => matches!(inner.kind, ExprKind::Lit(_)),
            ExprKind::Path(ref qpath) => matches!(
                self.cx.qpath_res(qpath, expr.hir_id),
                Res::Def(
                    DefKind::Const | DefKind::AssocConst | DefKind::ConstParam,
                    _
                )
            ),
            // Any other expression may change with the operand it bounds.
            _ => false,
        }
    }

    fn record_formula(&mut self, expr: &Expr<'_>) {
        if matches!(expr.kind, ExprKind::Closure(_)) {
            return;
        }
        let Some(span) = self.source_span(expr) else {
            return;
        };
        let Some(text) = self.snippet(span) else {
            return;
        };
        // A formula is the same with the parentheses around it or without.
        let text = match is_parenthesized(&text) {
            true => &text[1..text.len() - 1],
            false => &text[..],
        };
        let tokens = tokens(text);
        if tokens.len() < REPEATED_MIN_TOKENS || !balanced(&tokens) {
            return;
        }
        self.style
            .formulas
            .entry(tokens.into_iter().map(str::to_owned).collect())
            .or_default()
            .push((span, self.module));
    }

    /// Records the module-qualified paths of the annotation macros that generated the
    /// specification `def_id`, such as `thrust_macros::requires`.
    fn record_macro_paths(&mut self, def_id: LocalDefId) {
        for call_site in annotation_call_sites(self.cx.tcx, def_id) {
            self.record_macro_path(call_site);
        }
    }

    /// Records the path of the macro invoked at `call_site` (`#[a::b(..)]`, `a::b!(..)`) where
    /// it is written in the source and qualified.
    fn record_macro_path(&mut self, call_site: Span) {
        let Some(text) = self.snippet(call_site) else {
            return;
        };
        // The driver's `#[thrust_macros::context]` is not written by the user.
        if text.contains(crate::context_inject::INJECTED_MARK) {
            return;
        }
        let start = match text.strip_prefix("#![").or_else(|| text.strip_prefix("#[")) {
            Some(rest) => text.len() - rest.len(),
            None => 0,
        };
        let len = text[start..]
            .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':' || c.is_whitespace()))
            .unwrap_or(text.len() - start);
        let path = squash(&text[start..start + len]);
        if !path.contains("::") || path.starts_with("::") {
            return;
        }
        let written = text[start..start + len].trim_end();
        let span = call_site.from_inner(InnerSpan::new(start, start + written.len()));
        self.style
            .paths
            .entry((self.module, path))
            .or_default()
            .push(span);
    }

    fn record_path(&mut self, path: &rustc_hir::Path<'_>) {
        let [qualifiers @ .., _] = path.segments else {
            return;
        };
        let by_module = |seg: &rustc_hir::PathSegment<'_>| {
            matches!(seg.res, Res::Def(DefKind::Mod, _))
                || seg.ident.name == rustc_span::symbol::kw::Crate
        };
        if qualifiers.is_empty() || !qualifiers.iter().all(by_module) || !self.written(path.span) {
            return;
        }
        let text = path
            .segments
            .iter()
            .map(|seg| seg.ident.as_str())
            .collect::<Vec<_>>()
            .join("::");
        // A formula macro writes paths of its own at the spans of what it rewrites
        // (`crate::thrust_models::log_eq_args` for `==`); only a path written as such counts.
        let Some(written) = self.snippet(path.span).map(|s| squash(&s)) else {
            return;
        };
        let rest = written.strip_prefix(text.as_str());
        if !rest
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('<') || rest.starts_with("::<"))
        {
            return;
        }
        self.style
            .paths
            .entry((self.module, text))
            .or_default()
            .push(path.span);
    }
}

/// Where the annotation macros that generated the specification `def_id` are invoked, innermost
/// first. They are gone from HIR; the marker attribute the macro put on the item names its
/// expansion, and the macros it was expanded inside (the other attributes on the same item, a
/// `context` around it, the function an `invariant!` is written in) are the expansion's
/// ancestors.
fn annotation_call_sites(tcx: TyCtxt<'_>, def_id: LocalDefId) -> Vec<Span> {
    let markers = [
        annot::formula_fn_path(),
        annot::predicate_path(),
        annot::logic_path(),
    ];
    let spans: Vec<Span> = markers
        .iter()
        .flat_map(|path| tcx.get_attrs_by_path(def_id.to_def_id(), path))
        .map(|attr| attr.span())
        .collect();
    let mut sites = vec![];
    for span in spans {
        let mut expn = span.ctxt().outer_expn();
        while expn != ExpnId::root() {
            let data = expn.expn_data();
            if is_thrust_annotation_macro(tcx, &data) {
                sites.push(data.call_site);
            }
            expn = data.parent;
        }
    }
    sites
}

/// Whether `data` is the expansion of an attribute or function-like macro of `thrust_macros`,
/// not of a macro the specification happens to be written inside (`#[tracing::instrument]`).
fn is_thrust_annotation_macro(tcx: TyCtxt<'_>, data: &ExpnData) -> bool {
    let ExpnKind::Macro(MacroKind::Attr | MacroKind::Bang, _) = data.kind else {
        return false;
    };
    data.macro_def_id
        .is_some_and(|def_id| tcx.crate_name(def_id.krate).as_str() == "thrust_macros")
}

struct Comparison {
    less: String,
    less_constant: bool,
    op: &'static str,
    greater: String,
    greater_constant: bool,
}

fn is_binary(expr: &Expr<'_>, kind: BinOpKind) -> bool {
    matches!(expr.kind, ExprKind::Binary(op, _, _) if op.node == kind)
}

/// The operands of the `a == b` a formula macro rewrites into
/// `log_eq_args(&(a), &(b)).log_eq()` (or `.log_ne()` for `!=`).
fn rewritten_equality<'a, 'tcx>(expr: &'a Expr<'tcx>) -> Option<(&'a Expr<'tcx>, &'a Expr<'tcx>)> {
    let ExprKind::MethodCall(method, receiver, [], _) = expr.kind else {
        return None;
    };
    if !matches!(method.ident.as_str(), "log_eq" | "log_ne") {
        return None;
    }
    let ExprKind::Call(callee, [l, r]) = receiver.kind else {
        return None;
    };
    let ExprKind::Path(rustc_hir::QPath::Resolved(_, path)) = callee.kind else {
        return None;
    };
    if path.segments.last()?.ident.as_str() != "log_eq_args" {
        return None;
    }
    match (l.kind, r.kind) {
        (ExprKind::AddrOf(_, _, l), ExprKind::AddrOf(_, _, r)) => Some((l, r)),
        _ => None,
    }
}

/// Whether `text` is one parenthesized expression, `(..)` with the two parentheses matching.
fn is_parenthesized(text: &str) -> bool {
    if !(text.starts_with('(') && text.ends_with(')')) {
        return false;
    }
    let mut depth = 0usize;
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return i == text.len() - 1;
                }
            }
            _ => {}
        }
    }
    false
}

/// `text` without whitespace, to compare two spellings of one expression.
fn squash(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

/// Whether the delimiters of `tokens` match: a formula macro's rewriting (`old!(x)`) can leave
/// an expression a span that is not its text.
fn balanced(tokens: &[&str]) -> bool {
    let mut open = vec![];
    for token in tokens {
        match *token {
            "(" | "[" | "{" => open.push(*token),
            ")" | "]" | "}" => {
                let expected = match *token {
                    ")" => "(",
                    "]" => "[",
                    _ => "{",
                };
                if open.pop() != Some(expected) {
                    return false;
                }
            }
            _ => {}
        }
    }
    open.is_empty()
}

/// The tokens of `text`, comments and whitespace left out.
fn tokens(text: &str) -> Vec<&str> {
    use rustc_lexer::TokenKind;
    let mut pos = 0;
    let mut out = vec![];
    for token in rustc_lexer::tokenize(text, rustc_lexer::FrontmatterAllowed::No) {
        let len = token.len as usize;
        let trivia = matches!(
            token.kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        );
        if !trivia {
            out.push(&text[pos..pos + len]);
        }
        pos += len;
    }
    out
}
