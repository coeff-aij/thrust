//! The report as JSON lines, one object per site and per constraint, for a program to read.

use rustc_middle::mir::BasicBlock;
use rustc_middle::ty::TyCtxt;
use serde::Serialize;

use super::constraints::{Annotation, Constraint};
use super::failure::Failure;
use super::formula::Formula;
use super::outcome::{self, Conclusion};
use super::sites::{Names, Site, SiteKind};
use super::solution::{block_template, invariant, over, signature, Solution};
use super::{assumed, constraint_of, range, Entry, Items, Range};

/// One line of the report, its `kind` the variant's name.
#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
enum Line<'a> {
    /// What the report is: its version, the directory its relative files are in, and how its
    /// columns count.
    Report {
        version: u32,
        root: String,
        columns: Columns,
    },
    /// The crate's verdict, and how many obligations a failure is refuted at: one per query, or
    /// one per part.
    Verdict {
        verdict: &'a str,
        refutations: &'a str,
        /// What the solver answered when it is neither `sat` nor `unsat` (`Timeout(30s)`).
        message: Option<String>,
        /// Of a whole query without an answer, the functions its clauses come from, as a part
        /// line gives them.
        functions: Option<Vec<FnSpan>>,
        /// What `z3`, asked for the run of the whole query the solver refuted, answered instead
        /// (`sat`: the solvers disagree).
        z3_answer: Option<String>,
        /// Why the whole query, refuted, has no failure line.
        no_failure: Option<&'a str>,
    },
    Part {
        id: usize,
        clauses: usize,
        functions: Vec<FnSpan>,
        /// Where each goal the part checks is in the source (`file:line:col`).
        goals: Vec<&'a str>,
        verdict: &'a str,
        /// What the solver answered when it is neither `sat` nor `unsat`.
        message: Option<&'a str>,
        cached: bool,
        /// What `z3`, asked for the run of the part the solver refuted, answered instead.
        z3_answer: Option<String>,
        /// Why the part, refuted, has no failure line.
        no_failure: Option<&'a str>,
    },
    /// A function of the crate and what the analysis did with its body.
    Function {
        r#fn: &'a str,
        span: Range,
        /// `checked`, `trusted`, `unselected` or `not_analyzed`.
        body: &'static str,
        /// Why the body is not checked.
        reason: Option<&'static str>,
        /// Of a checked body with `THRUST_SPLIT`, the parts its clauses are in.
        parts: Option<&'a [usize]>,
        /// Of a checked body, the verdict of the query or of the parts its clauses are in.
        verdict: Option<&'static str>,
        /// Of a checked body, whether any clause made at it (or at a closure in it) is derivable:
        /// false when a goal in the body would be dropped, nothing analysed entering it.
        entered: Option<bool>,
        /// Of a checked body, where the `assume!`s in it and in its closures are written; left
        /// out when there is none.
        #[serde(skip_serializing_if = "Vec::is_empty")]
        assumes: Vec<Range>,
        /// The functions its body calls, by path then span.
        calls: Vec<Call>,
    },
    Site {
        r#fn: &'a str,
        site: String,
        span: Range,
        over: String,
        template: String,
        preds: Vec<Pred<'a>>,
        solution: Option<Vec<String>>,
        inferred: Option<String>,
    },
    Constraint {
        id: String,
        r#fn: &'a str,
        r#loop: Option<Range>,
        span: Option<Range>,
        obligation: &'a str,
        premises: Vec<Premise<'a>>,
        conclusion: &'a str,
    },
    Failure {
        /// The number of its part (`THRUST_SPLIT`).
        part: Option<usize>,
        constraint: String,
        r#fn: Option<&'a str>,
        span: Option<Range>,
        obligation: Option<&'a str>,
        premises: Option<Vec<Premise<'a>>>,
        conclusion: Option<&'a str>,
        run: Vec<Step<'a>>,
        /// Whether the run is `z3`'s, asked of a query the solver refuted without one.
        run_by_z3: bool,
        /// Why there is no run and no value, when the solver gives no refutation.
        no_run: Option<&'a str>,
        /// Whether the obligation is only known as the one the solver does not decide on its
        /// own, the others being satisfied.
        by_elimination: bool,
        truncated: bool,
        values: Vec<Value>,
        /// The functions whose inferred contract the run goes through.
        inferred: Vec<&'a str>,
        /// The written annotations the refuted obligation checks.
        annotation: Vec<Range>,
        /// The functions whose written `ensures` the run assumes at a call.
        assumes: Vec<FnSpan>,
        /// With `THRUST_REPORT_OUTCOME`, unless there is no refutation to tell by.
        #[serde(skip_serializing_if = "Option::is_none")]
        outcome: Option<Box<Outcome<'a>>>,
    },
}

/// How a span's columns count: from `base`, in `unit`, `end_column` after the last.
#[derive(Serialize)]
struct Columns {
    base: u32,
    unit: &'static str,
    end: &'static str,
}

/// What a refutation shows, not confirmed by a run: see [`outcome::Outcome`].
#[derive(Serialize)]
struct Outcome<'a> {
    /// `program_fails`, `function_fails`, `contract_broken` or `not_proved`.
    conclusion: &'static str,
    /// When `not_proved`, what it rests on that may hold of no run.
    rests_on: Vec<RestsOn<'a>>,
    /// When the program or a function fails, the checks before the obligation: the run may panic at
    /// one of these instead.
    checks_before: Vec<RestsOn<'a>>,
    /// The call the run starts from.
    start: Option<StartingCall>,
}

/// See [`outcome::Reason`].
#[derive(Serialize)]
struct RestsOn<'a> {
    what: &'a str,
    span: Option<Range>,
    annotation: bool,
}

/// See [`outcome::Start`].
#[derive(Serialize)]
struct StartingCall {
    r#fn: String,
    call: String,
}

/// A function and a span in it.
#[derive(Serialize)]
struct FnSpan {
    r#fn: String,
    span: Range,
}

/// A function a body calls, with its definition's span unless it is outside the crate.
#[derive(Serialize)]
struct Call {
    r#fn: String,
    span: Option<Range>,
}

/// A premise of a constraint, with the span it was made at when the clause tells it (an unknown
/// applied, at its template's code).
#[derive(Serialize)]
struct Premise<'a> {
    text: &'a str,
    span: Option<Range>,
}

#[derive(Serialize)]
struct Value {
    name: String,
    value: String,
}

#[derive(Serialize)]
struct Pred<'a> {
    name: &'a str,
    args: &'a [Option<String>],
}

#[derive(Serialize)]
struct Step<'a> {
    depth: usize,
    fact: String,
    /// The constraint deriving the fact, with what it stands for and where.
    via: Option<String>,
    obligation: Option<&'a str>,
    span: Option<Range>,
    /// The fact's unknown and the arguments the program names, as `fact` shows them.
    pred: &'a str,
    args: Vec<Value>,
}

pub(super) struct Json<'a, 'tcx> {
    pub(super) tcx: TyCtxt<'tcx>,
    pub(super) items: Items,
    pub(super) names: &'a Names,
    pub(super) solution: Option<Solution>,
    /// Each failure, or why a refuted query has none to show, with the number of its part
    /// (`THRUST_SPLIT`).
    pub(super) failures: Vec<(Option<usize>, Result<Failure, String>)>,
    pub(super) parts: &'a [super::Part],
    pub(super) functions: &'a [super::functions::Function],
    pub(super) verdict: &'a str,
    pub(super) message: Option<String>,
    /// Of a whole query without an answer, the functions its clauses come from.
    pub(super) query_functions: Option<Vec<super::parts::PartCode>>,
    /// What `z3`, asked for a run in place of the solver, answered instead, by the number of
    /// the part, `None` for the whole query.
    pub(super) z3_answers: Vec<(Option<usize>, String)>,
}

impl Json<'_, '_> {
    fn site<'a>(&'a self, entry: &'a Entry<'_>, site: &Site) -> Line<'a> {
        let render = |f: &dyn Fn(&Formula) -> Formula| match site.kind {
            SiteKind::Contract => signature(&entry.name, site, self.names, &f),
            _ => invariant(site, self.names, &f),
        };
        let kind = match site.kind {
            SiteKind::Contract => "contract".to_owned(),
            SiteKind::Loop(_) => "loop".to_owned(),
            SiteKind::Block(bb) => format!("{bb:?}"),
        };
        let preds = site
            .preds
            .iter()
            .filter_map(|p| self.names.preds.get(p))
            .map(|info| Pred {
                name: &info.name,
                args: &info.args,
            })
            .collect();
        let solution = self.solution.as_ref().filter(|s| s.solves(site));
        Line::Site {
            r#fn: &entry.name,
            site: kind,
            span: range(self.tcx, site.span),
            over: over(site),
            template: match site.kind {
                SiteKind::Contract => render(&Formula::clone),
                _ => block_template(site, self.names),
            },
            preds,
            solution: solution
                .filter(|_| self.items.solution)
                .map(|s| s.lines(site, self.names)),
            inferred: solution
                .filter(|_| self.items.inferred)
                .map(|s| render(&|f| s.apply(f))),
        }
    }

    fn constraint<'a>(
        &self,
        entry: &'a Entry<'_>,
        header: Option<BasicBlock>,
        c: &'a Constraint,
    ) -> Line<'a> {
        Line::Constraint {
            id: format!("{:?}", c.id),
            r#fn: &entry.name,
            r#loop: header
                .and_then(|h| entry.body.span(h, None))
                .map(|span| range(self.tcx, span)),
            span: c.span.map(|span| range(self.tcx, span)),
            obligation: &c.kind,
            premises: self.premises(c),
            conclusion: &c.conclusion,
        }
    }

    fn failure<'a>(
        &self,
        entries: &'a [Entry<'_>],
        part: Option<usize>,
        failure: &'a Failure,
    ) -> Line<'a> {
        let found = constraint_of(entries, failure.goal);
        let run = failure
            .run
            .iter()
            .map(|step| {
                let via = step.via.and_then(|id| constraint_of(entries, id));
                Step {
                    depth: step.depth,
                    fact: step.fact.clone(),
                    via: step.via.map(|id| format!("{id:?}")),
                    obligation: via.map(|(_, c)| c.kind.as_str()),
                    span: via.and_then(|(_, c)| c.span).map(|s| range(self.tcx, s)),
                    pred: &step.pred,
                    args: step
                        .args
                        .iter()
                        .map(|(name, value)| Value {
                            name: name.clone(),
                            value: value.clone(),
                        })
                        .collect(),
                }
            })
            .collect();
        Line::Failure {
            part,
            constraint: format!("{:?}", failure.goal),
            r#fn: found.map(|(e, _)| e.name.as_str()),
            span: found
                .and_then(|(_, c)| c.error_span)
                .map(|s| range(self.tcx, s)),
            obligation: found.map(|(_, c)| c.kind.as_str()),
            premises: found.map(|(_, c)| self.premises(c)),
            conclusion: found.map(|(_, c)| c.conclusion.as_str()),
            run,
            run_by_z3: failure.by_z3,
            no_run: failure.no_run.as_deref(),
            by_elimination: failure.by_elimination,
            truncated: failure.truncated,
            values: found
                .map(|(_, c)| failure.named_values(c))
                .unwrap_or_default()
                .into_iter()
                .map(|(name, value)| Value { name, value })
                .collect(),
            inferred: failure
                .inferred
                .iter()
                .filter_map(|def| entries.iter().find(|e| e.def == *def))
                .map(|e| e.name.as_str())
                .collect(),
            annotation: match found.map(|(_, c)| &c.annotation) {
                Some(Annotation::Checks(spans)) => {
                    spans.iter().map(|s| range(self.tcx, *s)).collect()
                }
                _ => Vec::new(),
            },
            assumes: assumed(self.tcx, entries, failure)
                .into_iter()
                .map(|(name, span)| FnSpan {
                    r#fn: name,
                    span: range(self.tcx, span),
                })
                .collect(),
            outcome: failure.outcome.as_ref().map(|o| Box::new(self.outcome(o))),
        }
    }

    fn outcome<'a>(&self, outcome: &'a outcome::Outcome) -> Outcome<'a> {
        let none = [].as_slice();
        let (conclusion, reasons, checks_before) = match &outcome.conclusion {
            Conclusion::ProgramFails(before) => ("program_fails", none, before.as_slice()),
            Conclusion::FunctionFails(before) => ("function_fails", none, before.as_slice()),
            Conclusion::ContractBroken => ("contract_broken", none, none),
            Conclusion::NotProved(reasons) => ("not_proved", reasons.as_slice(), none),
        };
        let rests_on = |reason: &'a outcome::Reason| RestsOn {
            what: &reason.what,
            span: reason.span.map(|s| range(self.tcx, s)),
            annotation: reason.annotation,
        };
        Outcome {
            conclusion,
            rests_on: reasons.iter().map(rests_on).collect(),
            checks_before: checks_before.iter().map(rests_on).collect(),
            start: outcome.start.as_ref().map(|start| StartingCall {
                r#fn: self.tcx.def_path_str(start.def.to_def_id()),
                call: start.call(self.tcx),
            }),
        }
    }

    fn premises<'a>(&self, c: &'a Constraint) -> Vec<Premise<'a>> {
        c.premises
            .iter()
            .zip(&c.premise_spans)
            .map(|(text, span)| Premise {
                text,
                span: span.map(|s| range(self.tcx, s)),
            })
            .collect()
    }

    fn z3_answer(&self, part: Option<usize>) -> Option<String> {
        let found = self.z3_answers.iter().find(|(p, _)| *p == part);
        found.map(|(_, answer)| answer.clone())
    }

    fn no_failure(&self, part: Option<usize>) -> Option<&str> {
        let found = self.failures.iter().find(|(p, _)| *p == part);
        found.and_then(|(_, failure)| Some(failure.as_ref().err()?.as_str()))
    }

    fn fn_spans(&self, functions: &[super::parts::PartCode]) -> Vec<FnSpan> {
        functions
            .iter()
            .map(|f| FnSpan {
                r#fn: f.r#fn.clone(),
                span: range(self.tcx, f.span),
            })
            .collect()
    }

    pub(super) fn write(
        &self,
        entries: &[Entry<'_>],
        out: &mut dyn std::io::Write,
    ) -> std::io::Result<()> {
        let mut line = |line: Line<'_>| writeln!(out, "{}", serde_json::to_string(&line)?);
        line(Line::Report {
            version: 4,
            root: std::env::current_dir()
                .unwrap_or_default()
                .display()
                .to_string(),
            columns: Columns {
                base: 1,
                unit: "char",
                end: "exclusive",
            },
        })?;
        line(Line::Verdict {
            verdict: self.verdict,
            refutations: if self.parts.is_empty() {
                "one per query"
            } else {
                "one per part"
            },
            message: self.message.clone(),
            functions: self
                .query_functions
                .as_ref()
                .map(|functions| self.fn_spans(functions)),
            z3_answer: self.z3_answer(None),
            no_failure: self.no_failure(None),
        })?;
        for part in self.parts {
            line(Line::Part {
                id: part.id,
                clauses: part.clauses,
                functions: self.fn_spans(&part.functions),
                goals: part.goals.iter().map(|goal| goal.shown.as_str()).collect(),
                verdict: part.verdict,
                message: part.message.as_deref(),
                cached: part.cached,
                z3_answer: self.z3_answer(Some(part.id)),
                no_failure: self.no_failure(Some(part.id)),
            })?;
        }
        for f in self.functions {
            line(Line::Function {
                r#fn: &f.name,
                span: range(self.tcx, f.span),
                body: f.check.status(),
                reason: f.check.reason(),
                parts: f.parts.as_deref(),
                verdict: f.verdict,
                entered: f.entered,
                assumes: f
                    .assumptions
                    .iter()
                    .map(|a| range(self.tcx, a.span))
                    .collect(),
                calls: f
                    .calls
                    .iter()
                    .map(|c| Call {
                        r#fn: c.name.clone(),
                        span: c.span.map(|s| range(self.tcx, s)),
                    })
                    .collect(),
            })?;
        }
        for (part, failure) in &self.failures {
            if let Ok(failure) = failure {
                line(self.failure(entries, *part, failure))?;
            }
        }
        // Without a solution, a site has only its template to show, if that was asked for.
        let shown = |site: &Site| {
            let solved = self.solution.as_ref().is_some_and(|s| s.solves(site));
            self.items.template || (solved && (self.items.solution || self.items.inferred))
        };
        for entry in entries.iter().filter(|entry| entry.listed) {
            let loop_sites = entry.loops.values().filter_map(|(site, _)| site.as_ref());
            let internal = entry.blocks.iter().filter(|_| self.items.internal);
            let entry_sites = entry.contract.iter().chain(loop_sites).chain(internal);
            for site in entry_sites.filter(|site| shown(site)) {
                line(self.site(entry, site))?;
            }
            if !self.items.constraints {
                continue;
            }
            for c in &entry.constraints {
                line(self.constraint(entry, None, c))?;
            }
            for (header, (_, constraints)) in &entry.loops {
                for c in constraints {
                    line(self.constraint(entry, Some(*header), c))?;
                }
            }
        }
        Ok(())
    }
}
