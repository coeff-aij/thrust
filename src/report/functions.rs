//! What the analysis did with the body of each function of the crate, as it recorded it
//! ([`crate::analyze::BodyChecks`]): checked, and in which query or parts, or why not. A body is
//! verified only when it was checked and the queries holding its clauses are `sat`.

use std::collections::HashSet;

use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::Span;

use crate::analyze::{AssumeSite, BodyCheck};
use crate::chc;

use super::{parts, Config, Input};

/// A function of the crate, with what the analysis did with its body.
pub struct Function {
    pub name: String,
    /// The whole function.
    pub span: Span,
    /// Its signature, where the human report places it.
    pub head: Span,
    pub check: BodyCheck,
    /// Of a checked body with `THRUST_SPLIT`, the parts its clauses are in, by number.
    pub parts: Option<Vec<usize>>,
    /// Of a checked body, the verdict of the query or of the parts its clauses are in.
    pub verdict: Option<&'static str>,
    /// Of a checked body, whether any clause made at it (or at a closure in it) is derivable
    /// ([`chc::passes::derivable_clause_ids`]), the clauses the pruning keeps before it drops the unused
    /// ones: a goal in the body would be in the query. A body none of whose clauses is, as one
    /// without a contract that nothing analysed enters, is never entered from a checked entry.
    pub entered: Option<bool>,
    /// Of a checked body, the `assume!`s in it and in the closures it holds.
    pub assumptions: Vec<AssumeSite>,
    /// The functions its body calls, by path then span.
    pub calls: Vec<Callee>,
}

/// A function a body calls.
pub struct Callee {
    pub name: String,
    /// Where it is defined, unless it is outside the crate.
    pub span: Option<Span>,
}

/// Each function of the crate the report shows, but the specification functions, in the order
/// of their code, and each one a macro writes that holds an `assume!`, so that every assumption
/// is listed. `verdict` is the whole query's, without `THRUST_SPLIT`.
pub fn functions(
    tcx: TyCtxt<'_>,
    config: &Config,
    input: &Input<'_>,
    verdict: &'static str,
) -> Vec<Function> {
    let derivable: Vec<chc::ClauseId> = chc::passes::derivable_clause_ids(input.system);
    let entered: HashSet<LocalDefId> = parts::code(tcx, input.system, &derivable)
        .into_iter()
        .map(|code| code.def)
        .collect();
    let holds_assume = |def: LocalDefId| input.assumptions.iter().any(|a| a.owner == def);
    let mut functions: Vec<Function> = tcx
        .mir_keys(())
        .iter()
        .copied()
        .filter(|def| {
            tcx.def_kind(*def).is_fn_like()
                && (config.reports(tcx, *def) || holds_assume(*def) && config.selects(tcx, *def))
        })
        .filter_map(|def| {
            let check = input
                .body_checks
                .get(&def)
                .copied()
                .unwrap_or(BodyCheck::NotAnalyzed("not reached by the analysis"));
            if check == BodyCheck::Specification {
                return None;
            }
            Some(function(tcx, input, &entered, def, check, verdict))
        })
        .collect();
    functions.sort_by_key(|f| f.span.lo());
    functions
}

fn function(
    tcx: TyCtxt<'_>,
    input: &Input<'_>,
    entered: &HashSet<LocalDefId>,
    def: LocalDefId,
    check: BodyCheck,
    verdict: &'static str,
) -> Function {
    let checked = check == BodyCheck::Checked;
    let split = !input.parts.is_empty();
    let in_parts: Vec<&parts::Part> = input
        .parts
        .iter()
        .filter(|p| p.functions.iter().any(|f| f.def == def))
        .collect();
    let verdicts: Vec<&'static str> = in_parts.iter().map(|p| p.verdict).collect();
    let verdict = if split {
        parts::crate_verdict(&verdicts)
    } else {
        verdict
    };
    let span = whole_span(tcx, def);
    // Those of the body and of its closures, not those of a nested `fn` item, a body of its own.
    let root = tcx.typeck_root_def_id(def.to_def_id());
    let assumptions = if checked {
        let mut assumptions: Vec<AssumeSite> = input
            .assumptions
            .iter()
            .filter(|a| {
                span.contains(a.span) && tcx.typeck_root_def_id(a.owner.to_def_id()) == root
            })
            .copied()
            .collect();
        assumptions.sort_by_key(|a| a.span.lo());
        assumptions
    } else {
        Vec::new()
    };
    Function {
        name: tcx.def_path_str(def.to_def_id()),
        span,
        head: tcx.def_span(def.to_def_id()).source_callsite(),
        check,
        parts: (checked && split).then(|| in_parts.iter().map(|p| p.id).collect()),
        verdict: checked.then_some(verdict),
        entered: checked.then(|| {
            let root = tcx.typeck_root_def_id(def.to_def_id());
            entered.iter().any(|d| {
                tcx.typeck_root_def_id(d.to_def_id()) == root
                    && (*d == def || def.to_def_id() == root)
            })
        }),
        assumptions,
        calls: callees(tcx, input, input.called_fns.get(&def)),
    }
}

fn whole_span(tcx: TyCtxt<'_>, def: LocalDefId) -> Span {
    tcx.hir_span_with_body(tcx.local_def_id_to_hir_id(def))
        .source_callsite()
}

fn callees(tcx: TyCtxt<'_>, input: &Input<'_>, called: Option<&HashSet<DefId>>) -> Vec<Callee> {
    let mut callees: Vec<Callee> = written_callees(tcx, input, called)
        .iter()
        .map(|callee| Callee {
            name: tcx.def_path_str(*callee),
            span: callee.as_local().map(|def| whole_span(tcx, def)),
        })
        .collect();
    callees.sort_by_key(|c| (c.name.clone(), c.span.map(|s| (s.lo(), s.hi()))));
    callees
}

/// The callees of a body as the report names functions: a closure a macro generated has no
/// function line of its own, so the functions it can make run stand in its place, transitively.
fn written_callees(
    tcx: TyCtxt<'_>,
    input: &Input<'_>,
    called: Option<&HashSet<DefId>>,
) -> HashSet<DefId> {
    let mut todo: Vec<DefId> = called.into_iter().flatten().copied().collect();
    let mut expanded = HashSet::new();
    let mut written = HashSet::new();
    while let Some(callee) = todo.pop() {
        if is_specification(tcx, input, callee) {
            continue;
        }
        match callee.as_local() {
            Some(def) if tcx.is_closure_like(callee) && !super::user_written(tcx, def) => {
                if expanded.insert(callee) {
                    todo.extend(input.called_fns.get(&def).into_iter().flatten().copied());
                }
            }
            Some(_) | None => {
                written.insert(callee);
            }
        }
    }
    written
}

/// A function that only states a formula: a predicate or logic function, or a closure in a
/// contract, `proof_assert!` or `invariant!`. Such a closure is created in an analysed body yet is
/// never analysed as code, so it has no body check (every closure that runs gets one: checked, or
/// its enclosing function's state, src/analyze/crate_.rs).
fn is_specification(tcx: TyCtxt<'_>, input: &Input<'_>, callee: DefId) -> bool {
    let Some(def) = callee.as_local() else {
        return false;
    };
    match input.body_checks.get(&def) {
        Some(BodyCheck::Specification) => true,
        None => tcx.is_closure_like(callee),
        Some(
            BodyCheck::Checked
            | BodyCheck::Trusted(_)
            | BodyCheck::Unselected(_)
            | BodyCheck::NotAnalyzed(_),
        ) => false,
    }
}

impl Function {
    /// `checked, in part 2 (sat)`, `checked, never entered (sat)`,
    /// `checked under 1 assumption (sat)`, `trusted: #[thrust::trusted]`.
    pub fn describe(&self) -> String {
        let status = self.check.status().replace('_', " ");
        if let Some(reason) = self.check.reason() {
            return format!("{status}: {reason}");
        }
        let verdict = self.verdict.unwrap_or_default();
        let status = match self.assumptions.len() {
            0 => status,
            1 => format!("{status} under 1 assumption"),
            n => format!("{status} under {n} assumptions"),
        };
        let entered = match self.never_entered() {
            true => ", never entered",
            false => "",
        };
        let parts = match self.parts.as_deref() {
            None => String::new(),
            Some([]) => ", with no clause".to_owned(),
            Some([part]) => format!(", in part {part}"),
            Some(parts) => {
                let parts: Vec<String> = parts.iter().map(usize::to_string).collect();
                format!(", in parts {}", parts.join(", "))
            }
        };
        format!("{status}{entered}{parts} ({verdict})")
    }

    fn never_entered(&self) -> bool {
        self.entered == Some(false)
    }
}

/// `4 functions: 2 checked (1 never entered), 1 trusted, 1 unselected`, and `; 1 \`assume!\`` when
/// the checked ones assume something.
pub fn summary(functions: &[Function]) -> String {
    let mut counts: Vec<(&'static str, usize)> = Vec::new();
    for f in functions {
        match counts
            .iter_mut()
            .find(|(status, _)| *status == f.check.status())
        {
            Some((_, n)) => *n += 1,
            None => counts.push((f.check.status(), 1)),
        }
    }
    counts.sort_by_key(|(status, _)| STATUSES.iter().position(|s| s == status));
    let counts: Vec<String> = counts
        .iter()
        .map(|(status, n)| {
            let never = functions
                .iter()
                .filter(|f| f.check.status() == *status && f.never_entered())
                .count();
            let never = match never {
                0 => String::new(),
                n => format!(" ({n} never entered)"),
            };
            format!("{n} {}{never}", status.replace('_', " "))
        })
        .collect();
    let noun = if functions.len() == 1 {
        "function"
    } else {
        "functions"
    };
    let assumptions: std::collections::HashSet<_> = functions
        .iter()
        .flat_map(|f| f.assumptions.iter().map(|a| a.formula))
        .collect();
    let assumed = match assumptions.len() {
        0 => String::new(),
        1 => "; 1 `assume!`".to_owned(),
        n => format!("; {n} `assume!`s"),
    };
    format!("{} {noun}: {}{assumed}", functions.len(), counts.join(", "))
}

const STATUSES: [&str; 4] = ["checked", "trusted", "unselected", "not_analyzed"];
