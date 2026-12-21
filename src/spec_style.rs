//! Style lints over the specifications, allowed by default: `#![warn(thrust::<name>)]` or
//! `-W thrust::<name>` enables one (README, "Specification style").
//!
//! A specification is the body of a function marked `#[thrust::formula_fn]`, `#[thrust::predicate]`
//! or `#[thrust::logic]`, which the annotation macros generate for every formula. Only the parts
//! written in the program's own source are linted: a span from a macro's expansion or in the
//! injected `std.rs` is skipped, as clippy's `nonminimal_bool` skips expansions.

use std::collections::HashMap;

use rustc_errors::{Applicability, SuggestionStyle};
use rustc_hir::def::{DefKind, Res};
use rustc_hir::intravisit::{self, FnKind, Visitor};
use rustc_hir::{BinOpKind, Expr, ExprKind, HirId, Node, UnOp};
use rustc_lint::{LateContext, LateLintPass, LintContext, LintStore};
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::{LocalDefId, LocalModDefId};
use rustc_span::hygiene::{ExpnData, ExpnId, ExpnKind, MacroKind};
use rustc_span::{FileName, InnerSpan, Span};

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
            item,
            module: cx.tcx.parent_module_from_def_id(def_id),
            style: self,
        };
        visitor.record_macro_paths(def_id);
        if let Some(generics) = cx.tcx.hir_get_generics(def_id) {
            visitor.visit_generics(generics);
        }
        visitor.visit_fn_decl(decl);
        visitor.visit_body(body);
    }

    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        self.report_repeated_formulas(cx);
        self.report_qualified_paths(cx);
    }
}

impl SpecStyle {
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
                    diag.help(
                        "name it with a `#[thrust_macros::predicate(inline)]`, which leaves the \
                         formula's translation as it is, or with a `predicate` or `logic` function",
                    );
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

struct SpecVisitor<'a, 'tcx> {
    cx: &'a LateContext<'tcx>,
    item: SpecItem,
    module: LocalModDefId,
    style: &'a mut SpecStyle,
}

impl<'tcx> Visitor<'tcx> for SpecVisitor<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.cx.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        self.check_negated_implication(expr);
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
        if span.from_expansion() || span.is_empty() {
            return false;
        }
        let file = self.cx.sess().source_map().lookup_source_file(span.lo());
        !matches!(&file.name, FileName::Custom(name) if name == crate::INJECTED_STD_FILE_NAME)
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

    /// `!a || b` and `!a || !b || c`: the longest prefix of negated disjuncts of a maximal `||`
    /// chain, followed by at least one disjunct, is `a && b ==> c`.
    fn check_negated_implication(&mut self, expr: &'tcx Expr<'tcx>) {
        let Some(rewrite) = self.implication_rewrite(expr) else {
            return;
        };
        self.cx.span_lint(NEGATED_IMPLICATION, rewrite.span, |diag| {
            diag.primary_message("a negated disjunct written as an implication");
            let help = match self.item {
                SpecItem::Formula => format!("write `{}`", rewrite.suggestion),
                SpecItem::ItemBody => format!(
                    "a predicate or logic body cannot use `==>`; write `{}` with `thrust_models::implies`",
                    rewrite.suggestion
                ),
            };
            diag.span_suggestion_with_style(
                rewrite.span,
                help,
                rewrite.suggestion,
                rewrite.applicability,
                SuggestionStyle::HideCodeInline,
            );
        });
    }

    /// Whether `expr` is a disjunction written in parentheses inside a disjunction that is
    /// itself reported, whose suggestion covers it.
    fn inside_reported_disjunction(&self, expr: &'tcx Expr<'tcx>) -> bool {
        let mut outer = expr;
        while let Some(parent) = self
            .parent_expr(outer)
            .filter(|p| is_binary(p, BinOpKind::Or))
        {
            let is_top = !self.inside_chain(parent, BinOpKind::Or);
            if is_top && self.implication_rewrite(parent).is_some() {
                return true;
            }
            outer = parent;
        }
        false
    }

    /// The implication that `expr` is written as a disjunction of, if it is one.
    fn implication_rewrite(&self, expr: &'tcx Expr<'tcx>) -> Option<Rewrite> {
        if !is_binary(expr, BinOpKind::Or)
            || self.inside_chain(expr, BinOpKind::Or)
            || self.inside_reported_disjunction(expr)
        {
            return None;
        }
        let disjuncts = self.flatten(expr, BinOpKind::Or);
        let negated: Vec<&Expr<'_>> = disjuncts
            .iter()
            .map_while(|d| match d.kind {
                ExprKind::Unary(UnOp::Not, inner) => Some(inner),
                _ => None,
            })
            .take_while(|inner| self.negation_written(inner))
            .collect();
        if negated.is_empty() || negated.len() == disjuncts.len() {
            return None;
        }
        let rest = &disjuncts[negated.len()..];
        let lhs = negated
            .iter()
            .map(|e| self.conjunct_text(e))
            .collect::<Option<Vec<_>>>()?;
        let chain = self.chain_span(&disjuncts, "||")?;
        let rhs = self.snippet(self.chain_span(rest, "||")?)?;
        // Where the formula macro's parentheses stand for the chain's, the chain is written
        // without parentheses of its own and is a whole formula.
        let span = self.source_span(expr)?;
        let whole = self.snippet(span)?;
        let chain_text = self.snippet(chain)?;
        let parenthesized = is_parenthesized(&whole);
        let inside = if parenthesized {
            &whole[1..whole.len() - 1]
        } else {
            &whole[..]
        };
        if inside.trim() != chain_text {
            return None;
        }
        let (suggestion, applicability) = match self.item {
            SpecItem::Formula => {
                let implication = format!("{} ==> {rhs}", lhs.join(" && "));
                let wrap = self.implication_needs_parens(expr, parenthesized);
                (wrap_if(wrap, implication), Applicability::MachineApplicable)
            }
            // A call needs no parentheses around it, nor around an argument.
            SpecItem::ItemBody => {
                let premise = match &lhs[..] {
                    [one] => unparenthesized(one),
                    _ => lhs.join(" && "),
                };
                let call = format!("implies({premise}, {})", unparenthesized(&rhs));
                (call, Applicability::MaybeIncorrect)
            }
        };
        Some(Rewrite {
            span,
            suggestion,
            applicability,
        })
    }

    /// Whether `expr`, rewritten as an implication, needs parentheses where it stands. It needs
    /// none as an argument of a call written in the source, a closure's or a block's value, or a
    /// whole contract formula, which the contract macros join by `&&` in parentheses of their
    /// own; `written_parens` says the author parenthesized the disjunction. The calls a formula
    /// macro writes (`implies` for a `==>`) take operators' operands.
    fn implication_needs_parens(&self, expr: &Expr<'_>, written_parens: bool) -> bool {
        match self.cx.tcx.parent_hir_node(expr.hir_id) {
            // The `&&` that joins the formulas of a contract has the span of the macro's
            // parentheses, and so does a `&&` written as the whole formula; only the written one
            // has `&&` written between its operands.
            Node::Expr(parent) if parent.span.from_expansion() => match parent.kind {
                ExprKind::Binary(op, l, r) if op.node == BinOpKind::And => {
                    // Parentheses the author wrote stay in a `&&` chain whose operands are not
                    // all written (an `old!` operand): without them `==>` would take the
                    // whole chain before it as its premise.
                    written_parens || self.chain_span(&[l, r], "&&").is_some()
                }
                // A call the author wrote keeps its callee's span, though the macro gives the
                // call another; `implies` of a `==>` has no written callee.
                ExprKind::Call(callee, args) if self.written(callee.span) => {
                    !args.iter().any(|a| a.hir_id == expr.hir_id)
                }
                _ => true,
            },
            Node::Expr(parent) => match parent.kind {
                ExprKind::Call(_, args) | ExprKind::MethodCall(_, _, args, _) => {
                    !args.iter().any(|a| a.hir_id == expr.hir_id)
                }
                ExprKind::Closure(_) => false,
                // Under any other operator or expression, keeping the parentheses is safe.
                _ => true,
            },
            Node::Block(_) => false,
            // A statement, a `let` or another node: parentheses are safe where unsure.
            _ => true,
        }
    }

    /// Whether the `!` whose operand is `inner` is written as `!` followed by `inner`'s text. A
    /// formula macro's rewriting (`old!(x)`) can leave an operand a span that is not its text.
    fn negation_written(&self, inner: &Expr<'_>) -> bool {
        let Node::Expr(not) = self.cx.tcx.parent_hir_node(inner.hir_id) else {
            return false;
        };
        let (Some(not_span), Some(inner_span)) = (self.source_span(not), self.source_span(inner))
        else {
            return false;
        };
        let bang = self.snippet(not_span.until(inner_span));
        bang.is_some_and(|b| b.trim() == "!") && not_span.hi() == inner_span.hi()
    }

    /// The text of `expr` as a conjunct: its parentheses dropped where `&&` binds looser than
    /// what they enclose.
    fn conjunct_text(&self, expr: &Expr<'_>) -> Option<String> {
        let text = self.snippet(expr.span)?;
        let keep = is_binary(expr, BinOpKind::Or) || text.contains("==>");
        if is_parenthesized(&text) && !keep {
            return Some(text[1..text.len() - 1].trim().to_owned());
        }
        Some(text)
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
    /// specification `def_id`, such as `thrust_macros::requires`. They are gone from HIR; the
    /// marker attribute the macro put on the item names its expansion, and the macros it was
    /// expanded inside (the other attributes on the same item, a `context` around it, the
    /// function an `invariant!` is written in) are the expansion's ancestors.
    fn record_macro_paths(&mut self, def_id: LocalDefId) {
        let tcx = self.cx.tcx;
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
        for span in spans {
            let mut expn = span.ctxt().outer_expn();
            while expn != ExpnId::root() {
                let data = expn.expn_data();
                if self.is_thrust_annotation_macro(&data) {
                    self.record_macro_path(data.call_site);
                }
                expn = data.parent;
            }
        }
    }

    /// Whether `data` is the expansion of an attribute or function-like macro of `thrust_macros`,
    /// not of a macro the specification happens to be written inside (`#[tracing::instrument]`).
    fn is_thrust_annotation_macro(&self, data: &ExpnData) -> bool {
        let ExpnKind::Macro(MacroKind::Attr | MacroKind::Bang, _) = data.kind else {
            return false;
        };
        data.macro_def_id
            .is_some_and(|def_id| self.cx.tcx.crate_name(def_id.krate).as_str() == "thrust_macros")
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

struct Comparison {
    less: String,
    less_constant: bool,
    op: &'static str,
    greater: String,
    greater_constant: bool,
}

/// What `implication_rewrite` suggests for a disjunction.
struct Rewrite {
    span: Span,
    suggestion: String,
    applicability: Applicability,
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

/// `text` without the parentheses around it, if it is one parenthesized expression.
fn unparenthesized(text: &str) -> String {
    match is_parenthesized(text) {
        true => text[1..text.len() - 1].trim().to_owned(),
        false => text.to_owned(),
    }
}

fn wrap_if(wrap: bool, text: String) -> String {
    if wrap {
        format!("({text})")
    } else {
        text
    }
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
