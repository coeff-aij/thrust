//! The clauses of the system as the report shows them: where in the code each was made, what
//! obligation it stands for, and its formula over the program's variables.

use std::collections::{BTreeMap, HashMap, HashSet};

use rustc_middle::mir::{self, BasicBlock};
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::{DefId, DefIndex, LocalDefId};
use rustc_span::Span;

use crate::analyze::{Checks, ContractAnnotations, TemplateSite};
use crate::chc;
use crate::refine::{EntryValue, VarPath};
use crate::rty::FunctionParamIdx;

use super::body::{DefBody, NameKind};
use super::formula::{self, show, Formula, Name, Term};
use super::signature_span;
use super::sites::{Names, Owner};

/// Where a clause was made, read from the spans it was made in (see
/// [`crate::chc::debug::SpanFieldsLayer`]).
#[derive(Debug, Clone, Copy, Default)]
pub struct Provenance {
    pub def: Option<LocalDefId>,
    pub bb: Option<BasicBlock>,
    pub stmt: Option<usize>,
    pub checks: Option<Checks>,
}

impl Provenance {
    pub fn of(debug_info: &chc::DebugInfo) -> Self {
        let def = debug_info.number("def_index").map(|i| LocalDefId {
            local_def_index: DefIndex::from_u32(i as u32),
        });
        let bb = debug_info
            .number("bb_index")
            .map(|i| BasicBlock::from_u32(i as u32));
        let stmt = debug_info.number("stmt_idx").map(|i| i as usize);
        let checks = Checks::of(debug_info);
        Provenance {
            def,
            bb,
            stmt,
            checks,
        }
    }

    /// The span of the code the clause was made at: its statement or terminator (a return's,
    /// empty after the closing brace, widened over the brace), or else its function's signature.
    pub fn span(&self, tcx: TyCtxt<'_>) -> Option<Span> {
        let def = self.def?;
        Some(
            self.span_in_body(tcx)
                .unwrap_or_else(|| signature_span(tcx, def)),
        )
    }

    /// The span of the statement or terminator the clause was made at, `None` for a clause made
    /// at no code of a body (see [`Self::span`]).
    pub fn span_in_body(&self, tcx: TyCtxt<'_>) -> Option<Span> {
        let def = self.def?.to_def_id();
        let body = tcx.is_mir_available(def).then(|| tcx.optimized_mir(def));
        body.zip(self.bb).and_then(|(body, bb)| {
            let span = super::body::span_in(body, bb, self.stmt)?;
            if !span.is_empty() {
                return Some(span);
            }
            if !self.at_return(body) {
                return None;
            }
            let brace = span.with_lo(rustc_span::BytePos(span.lo().0.checked_sub(1)?));
            let snippet = tcx.sess.source_map().span_to_snippet(brace).ok()?;
            (snippet == "}").then_some(brace)
        })
    }

    /// Where an error of the clause goes: its span, or for one made at a return, its function's
    /// signature.
    pub fn error_span(&self, tcx: TyCtxt<'_>) -> Option<Span> {
        let def = self.def?;
        if tcx.is_mir_available(def) && self.at_return(tcx.optimized_mir(def)) {
            return Some(signature_span(tcx, def));
        }
        self.span(tcx)
    }

    /// Whether the clause was made at a return: the terminator of its block, not a statement.
    pub fn at_return(&self, body: &mir::Body<'_>) -> bool {
        let terminator = self
            .bb
            .filter(|_| self.stmt.is_none())
            .and_then(|bb| body.basic_blocks.get(bb)?.terminator.as_ref());
        matches!(
            terminator.map(|t| &t.kind),
            Some(mir::TerminatorKind::Return)
        )
    }
}

#[derive(Debug, Clone)]
pub struct Constraint {
    pub id: chc::ClauseId,
    pub span: Option<Span>,
    pub kind: String,
    pub premises: Vec<String>,
    /// Where each premise was made, as far as the clause tells: an unknown applied, at the code
    /// of its template (see [`template_span`]); `None` for the others.
    pub premise_spans: Vec<Option<Span>>,
    pub conclusion: String,
    /// The premises implying the conclusion.
    pub formula: String,
    /// The name of each variable of the clause, by its index.
    pub vars: Vec<String>,
    pub annotation: Annotation,
    /// See [`Provenance::error_span`].
    pub error_span: Option<Span>,
}

/// The written annotation a constraint checks or assumes, by its spans.
#[derive(Debug, Clone)]
pub enum Annotation {
    None,
    /// The goal checks it: an `ensures` at a return, a `requires` at a call.
    Checks(Vec<Span>),
    /// The result of a call to the function, as its `ensures` states it.
    Assumes(DefId, Vec<Span>),
}

/// Whether `def_id` is one of the functions a panic calls: the panic language items (those of
/// `assert!`, `panic!`, a failed bounds or overflow check) and `std::rt::begin_panic`.
pub fn is_panic(tcx: TyCtxt<'_>, def_id: rustc_span::def_id::DefId) -> bool {
    use rustc_hir::LangItem;
    let lang_item = tcx.as_lang_item(def_id);
    let panics = matches!(
        lang_item,
        Some(
            LangItem::Panic
                | LangItem::PanicNounwind
                | LangItem::PanicFmt
                | LangItem::PanicDisplay
                | LangItem::ConstPanicFmt
                | LangItem::PanicBoundsCheck
                | LangItem::PanicMisalignedPointerDereference
                | LangItem::PanicCannotUnwind
                | LangItem::PanicInCleanup
                | LangItem::PanicAddOverflow
                | LangItem::PanicSubOverflow
                | LangItem::PanicMulOverflow
                | LangItem::PanicDivOverflow
                | LangItem::PanicRemOverflow
                | LangItem::PanicNegOverflow
                | LangItem::PanicShrOverflow
                | LangItem::PanicShlOverflow
        )
    );
    panics || tcx.is_diagnostic_item(rustc_span::sym::begin_panic, def_id)
}

/// What obligation the clause stands for, from the code it was made in and the template its head
/// belongs to, and the written annotation it checks or assumes.
fn kind(
    tcx: TyCtxt<'_>,
    clause: &chc::Clause,
    provenance: &Provenance,
    body: Option<&DefBody<'_>>,
    names: &Names,
    input: &super::Input<'_>,
) -> (String, Annotation) {
    let annotations = input.contract_annotations;
    let plain = |kind: String| (kind, Annotation::None);
    let head_owner = match clause.head.pred {
        chc::Pred::Var(p) => names.preds.get(&p).map(|info| info.owner),
        _ => None,
    };
    let goal = matches!(&clause.head.pred, chc::Pred::Known(p) if p.is_bottom());
    let span_name = clause.debug_info.get("span").unwrap_or("");
    if let (Some(def), None) = (provenance.def, provenance.bb) {
        if let Some(kind) = kind_outside_body(tcx, span_name, def.to_def_id(), annotations) {
            return kind;
        }
    }
    if matches!(span_name, "def" | "refine_fn_def") || provenance.bb.is_none() {
        return plain(match head_owner {
            Some(Owner::Block { bb, .. }) if bb == mir::START_BLOCK => "function entry".to_owned(),
            _ if goal => "contract check".to_owned(),
            _ => "function".to_owned(),
        });
    }
    let (Some(body), Some(bb)) = (body, provenance.bb) else {
        return plain(span_name.to_owned());
    };
    if provenance.checks == Some(Checks::Range) {
        return plain("overflow check".to_owned());
    }
    if span_name == "array_element" && goal {
        return plain(
            "a function pointer in an array, whose elements' type states no precondition: a \
             tuple, a struct or a `Some` instead of the array keeps the one of the function"
                .to_owned(),
        );
    }
    if let Some(stmt) = provenance.stmt {
        let written = provenance
            .def
            .and_then(|def| annotations.get(&def.to_def_id()));
        return match written.filter(|_| goal) {
            Some(written) => written_refinement(body, bb, stmt, written)
                .unwrap_or_else(|| plain("statement".to_owned())),
            None => plain("statement".to_owned()),
        };
    }
    let Some(terminator) = body.terminator(bb) else {
        return plain(span_name.to_owned());
    };
    // A method without a contract of its own has that of the trait method it implements.
    let written = |def_id: DefId| {
        let trait_item = || tcx.opt_associated_item(def_id)?.trait_item_def_id;
        annotations
            .get(&def_id)
            .or_else(|| annotations.get(&trait_item()?))
    };
    let callee = match &terminator.kind {
        mir::TerminatorKind::Call { func, .. } => func.const_fn_def().map(|(callee, _)| callee),
        _ => None,
    };
    let assertion = match &terminator.kind {
        mir::TerminatorKind::Assert { msg, .. } => Some(&**msg),
        _ => None,
    };
    match provenance.checks {
        Some(Checks::Return) if goal => {
            let ensures = provenance.def.and_then(|def| written(def.to_def_id()));
            let spans = ensures.map(|a| a.ensures.clone()).unwrap_or_default();
            ("ensures".to_owned(), Annotation::Checks(spans))
        }
        Some(Checks::Return) => plain(match head_owner {
            Some(Owner::Contract { ret: true, .. }) => "return value".to_owned(),
            _ => "return".to_owned(),
        }),
        Some(Checks::Jump(target)) if body.is_loop_header(target) => {
            let kind = if body.loop_contains(target, bb) {
                "loop preservation".to_owned()
            } else {
                "loop entry".to_owned()
            };
            let written = provenance
                .def
                .and_then(|def| input.invariant_annotations.get(&(def, target)));
            match written.filter(|_| goal) {
                Some(spans) => (kind, Annotation::Checks(spans.clone())),
                None => plain(kind),
            }
        }
        Some(Checks::Assert) => {
            plain(assertion.map_or_else(|| "runtime check".to_owned(), runtime_check))
        }
        Some(Checks::ProofAssert) => plain("proof_assert!".to_owned()),
        Some(Checks::Argument) => {
            let Some(callee) = callee else {
                // The analysis reads a bounds check with the access after it as a call of `index`.
                let of_call = || "argument of a call".to_owned();
                return plain(assertion.map_or_else(of_call, runtime_check));
            };
            if is_panic(tcx, callee) {
                return plain("assertion".to_owned());
            }
            match head_owner {
                // The callee's contract, or that of the method a call to a trait method resolves
                // to.
                Some(Owner::Contract { def, ret: false }) => plain(format!(
                    "argument of `{}`",
                    tcx.def_path_str(def.to_def_id())
                )),
                _ if goal => {
                    let spans = written(callee).map(|a| a.requires.clone());
                    (
                        format!("precondition of `{}`", tcx.def_path_str(callee)),
                        Annotation::Checks(spans.unwrap_or_default()),
                    )
                }
                _ => plain(format!("argument of `{}`", tcx.def_path_str(callee))),
            }
        }
        Some(Checks::CallResult | Checks::Jump(_) | Checks::Range) | None => {
            let Some(callee) = callee else {
                return plain(match (&terminator.kind, provenance.checks) {
                    (mir::TerminatorKind::Call { .. }, _) => "call".to_owned(),
                    (mir::TerminatorKind::SwitchInt { .. }, _) => "branch".to_owned(),
                    (mir::TerminatorKind::Drop { .. }, _) => "drop".to_owned(),
                    (mir::TerminatorKind::Return, _) => "return".to_owned(),
                    (mir::TerminatorKind::Assert { msg, .. }, _) => runtime_check(msg),
                    (_, Some(Checks::Jump(target))) => format!("jump to {target:?}"),
                    (_, Some(Checks::CallResult)) => "call".to_owned(),
                    _ => span_name.to_owned(),
                });
            };
            if is_panic(tcx, callee) {
                return plain("assertion".to_owned());
            }
            let name = tcx.def_path_str(callee);
            if goal {
                return plain(format!("check at the call to `{name}`"));
            }
            let kind = format!("after call to `{name}`");
            match written(callee).filter(|a| !a.ensures.is_empty()) {
                Some(a) => (kind, Annotation::Assumes(callee, a.ensures.clone())),
                None => plain(kind),
            }
        }
    }
}

/// What an assertion of rustc's checks.
pub fn runtime_check(msg: &mir::AssertMessage<'_>) -> String {
    match msg {
        mir::AssertKind::BoundsCheck { .. } => "bounds check".to_owned(),
        mir::AssertKind::Overflow(op, ..) => format!("overflow check of {op:?}"),
        mir::AssertKind::OverflowNeg(..) => "overflow check of negation".to_owned(),
        mir::AssertKind::DivisionByZero(..) => "division by zero check".to_owned(),
        mir::AssertKind::RemainderByZero(..) => "remainder by zero check".to_owned(),
        _ => "runtime check".to_owned(),
    }
}

/// The obligation and the annotation of a clause about `def` made at no code of its body, by the
/// span it was made in.
fn kind_outside_body(
    tcx: TyCtxt<'_>,
    span_name: &str,
    def: DefId,
    annotations: &HashMap<DefId, ContractAnnotations>,
) -> Option<(String, Annotation)> {
    let (kind, annotation) = match span_name {
        "refining_requires" => {
            let spans = annotations.get(&def).map(|a| a.requires.clone());
            (
                "the trait's `requires` implying the impl's",
                Annotation::Checks(spans.unwrap_or_default()),
            )
        }
        "refining_ensures" => {
            let trait_method = tcx.opt_associated_item(def)?.trait_item_def_id?;
            let spans = annotations.get(&trait_method).map(|a| a.ensures.clone());
            (
                "the impl's `ensures` implying the trait's",
                Annotation::Checks(spans.unwrap_or_default()),
            )
        }
        "logic_fn_definition" => ("result within its type", Annotation::None),
        "logic_fn_variant" => ("decrease of the variant", Annotation::None),
        _ => return None,
    };
    Some((kind.to_owned(), annotation))
}

/// The written refinement of the parameter statement `stmt` of `bb` writes through, which a goal
/// made at the statement checks: `*x = -1` against `param(x: &mut { v: i64 | v >= 0 })`.
fn written_refinement(
    body: &DefBody<'_>,
    bb: BasicBlock,
    stmt: usize,
    written: &ContractAnnotations,
) -> Option<(String, Annotation)> {
    let statement = body.body.basic_blocks.get(bb)?.statements.get(stmt)?;
    let mir::StatementKind::Assign(assign) = &statement.kind else {
        return None;
    };
    let local = assign.0.local;
    if !(1..=body.body.arg_count).contains(&local.index()) {
        return None;
    }
    let spans = written
        .params
        .get(&crate::analyze::function_param_of_local(local))?;
    let kind = format!("refinement of `{}`", body.local_name(local));
    Some((kind, Annotation::Checks(spans.clone())))
}

/// A union-find over the clause's variables.
struct Classes {
    parent: Vec<usize>,
}

impl Classes {
    fn new(n: usize) -> Self {
        Classes {
            parent: (0..n).collect(),
        }
    }

    fn find(&mut self, v: usize) -> usize {
        if self.parent[v] != v {
            let root = self.find(self.parent[v]);
            self.parent[v] = root;
        }
        self.parent[v]
    }

    fn union(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        self.parent[hi] = lo;
    }
}

/// The two sides of `f` if it is an equation.
fn equation<V>(f: &chc::Formula<V>) -> Option<(&chc::Term<V>, &chc::Term<V>)> {
    match f {
        chc::Formula::Atom(chc::Atom {
            guard: None,
            pred: chc::Pred::Known(p),
            args,
        }) if *p == chc::KnownPred::EQUAL && args.len() == 2 => Some((&args[0], &args[1])),
        _ => None,
    }
}

/// The names the clause's variables may take, best first: what an argument of a predicate of
/// the same function stands for in its template (the body's atoms before the head's), then the
/// program variable a typing environment entry mapped to it, also one a block before held (the
/// existentials of an inherited precondition, the variables of a written invariant among them),
/// and a parameter's value on entry. The arguments of another function's
/// predicates are named in that function, so they name nothing here. A variable the clause's code
/// may have moved out names no value. Each name comes with its kind, which ranks it.
fn candidate_names(
    clause: &chc::Clause,
    def: Option<LocalDefId>,
    names: &Names,
    body: Option<&DefBody<'_>>,
) -> Vec<(chc::TermVarIdx, String, NameKind)> {
    let mut candidates = Vec::new();
    let atoms = clause
        .body
        .atoms
        .iter()
        .chain(std::iter::once(&clause.head));
    for atom in atoms {
        let chc::Pred::Var(p) = atom.pred else {
            continue;
        };
        let Some(info) = names.preds.get(&p) else {
            continue;
        };
        if Some(info.owner.def()) != def {
            continue;
        }
        // `info.args` follows the order the arguments are shown in.
        let shown = names.arrange(p, &atom.args);
        for (arg, name) in shown.iter().zip(&info.args) {
            if let (chc::Term::Var(v), Some(name)) = (arg, name) {
                let kind = body.map_or(NameKind::Program, |body| body.kind_of_name(name));
                candidates.push((*v, name.clone(), kind));
            }
        }
    }
    let origin = &clause.origin;
    let entries = origin
        .environment
        .iter()
        .chain(&origin.body)
        .chain(std::iter::once(&origin.head));
    let Some(body) = body else {
        return candidates;
    };
    let provenance = Provenance::of(&clause.debug_info);
    let moved = |local| {
        let at = provenance.bb.map(|bb| (bb, provenance.stmt));
        at.is_some_and(|(bb, stmt)| body.moved_before(local, bb, stmt))
    };
    // The head of these clauses is about the value the function returns.
    if let Some("refining_ensures" | "logic_fn_definition") = clause.debug_info.get("span") {
        let head = origin.head.mappings().iter();
        candidates.extend(
            head.filter(|mapping| mapping.var().is_none())
                .map(|mapping| (mapping.chc_var(), "result".to_owned(), NameKind::Program)),
        );
    }
    for entry in entries {
        for mapping in entry.mappings() {
            let v = mapping.chc_var();
            let Some(var) = mapping.var() else {
                continue;
            };
            let param = var.downcast_ref::<FunctionParamIdx>();
            if let Some(idx) = param.filter(|_| provenance.bb.is_none()) {
                candidates.push((v, body.param_name(idx.index()), NameKind::Program));
            }
            if let Some(path) = path_of(var).filter(|path| !moved(path.local)) {
                let kind = match body.names_local(path.local) {
                    true => NameKind::Program,
                    false => NameKind::Temporary,
                };
                candidates.push((v, body.path_name(&path), kind));
            }
            // A clause may show the parameter's current value, or its components, beside it.
            if let Some(EntryValue(local)) = var.downcast_ref::<EntryValue>() {
                let name = body.entry_value_name(local.index() - 1, true);
                candidates.push((v, name, NameKind::EntryValue));
            }
        }
    }
    candidates
}

/// What a variable of the analysis holds, as the code that made it described it, or as the local
/// it is.
pub fn path_of(var: &chc::debug::ErasedVar) -> Option<VarPath> {
    use crate::refine::Var;
    if let Some(path) = var.downcast_ref::<VarPath>() {
        return Some(path.clone());
    }
    let free = |v: &crate::rty::RefinedTypeVar<Var>| match v {
        crate::rty::RefinedTypeVar::Free(v) => Some(*v),
        _ => None,
    };
    let var = match var.downcast_ref::<Var>() {
        Some(var) => *var,
        None => free(var.downcast_ref::<crate::rty::RefinedTypeVar<Var>>()?)?,
    };
    match var {
        Var::Local(local) => Some(VarPath {
            local,
            steps: Vec::new(),
        }),
        Var::Temp(_) => None,
    }
}

/// The clause as premises and a conclusion over named variables, and the name of each variable: variables equal to one another
/// are merged, a variable without a name that a premise defines is replaced by its definition,
/// and a goal's negated premise becomes its conclusion.
fn render(
    id: chc::ClauseId,
    clause: &chc::Clause,
    def: Option<LocalDefId>,
    names: &Names,
    body: Option<&DefBody<'_>>,
) -> (Vec<Formula>, Formula, Vec<Name>) {
    let mut premises: Vec<chc::Formula> = clause
        .body
        .atoms
        .iter()
        .filter(|a| !matches!(a.pred, chc::Pred::Var(p) if names.always_true.contains(&p)))
        .cloned()
        .map(chc::Formula::Atom)
        .chain(chc::conjuncts(&clause.body.formula))
        .flat_map(|f| chc::conjuncts(&formula::tidy(f)))
        .collect();

    let mut classes = Classes::new(clause.vars.len());
    premises.retain(|p| match equation(p) {
        Some((chc::Term::Var(a), chc::Term::Var(b))) => {
            classes.union(a.index(), b.index());
            false
        }
        _ => true,
    });

    let mut class_name: BTreeMap<usize, String> = BTreeMap::new();
    let mut used = HashSet::new();
    let mut candidates = candidate_names(clause, def, names, body);
    // Of two names of one value, the better kind (see `NameKind`).
    candidates.sort_by_key(|(_, _, kind)| *kind);
    for (v, name, _) in candidates {
        let class = classes.find(v.index());
        if class_name.contains_key(&class) || used.contains(&name) {
            continue;
        }
        used.insert(name.clone());
        class_name.insert(class, name);
    }
    // A variable of the clause the program does not name: `__tmp_chc_c<clause>_<n>`.
    let mut unnamed = HashSet::new();
    let var_names: Vec<Name> = clause
        .vars
        .indices()
        .map(|v| {
            let class = classes.find(v.index());
            match class_name.get(&class) {
                Some(name) => Name::new(name),
                None => {
                    let name = Name::new(&format!("__tmp_chc_{id:?}_{class}"));
                    unnamed.insert(name);
                    name
                }
            }
        })
        .collect();
    let rename = |f: chc::Formula| f.map_var(|v| var_names[v.index()]);
    let mut premises: Vec<Formula> = premises.into_iter().map(rename).collect();
    let mut conclusion = rename(clause.head.clone().into());

    // Replace each unnamed variable a premise defines by its definition.
    let definition = |p: &Formula| {
        let (a, b) = equation(p)?;
        [(a, b), (b, a)]
            .into_iter()
            .find_map(|(lhs, rhs)| match lhs {
                Term::Var(v) if unnamed.contains(v) && rhs.fv().all(|w| w != v) => {
                    Some((*v, rhs.clone()))
                }
                _ => None,
            })
    };
    while let Some((i, (var, def))) = premises
        .iter()
        .enumerate()
        .find_map(|(i, p)| Some((i, definition(p)?)))
    {
        premises.remove(i);
        let subst = |f: Formula| f.subst_var(|v| if v == var { def.clone() } else { Term::Var(v) });
        premises = premises.into_iter().map(subst).collect();
        conclusion = subst(conclusion);
    }

    // Tidied as one conjunction, as the formula shown is.
    let mut premises: Vec<Formula> = formula::equalities(
        premises
            .into_iter()
            .flat_map(|f| chc::conjuncts(&formula::tidy(f)))
            .collect(),
    );
    let mut conclusion = formula::tidy(conclusion);
    // A goal's last premise is the negated property it checks.
    if conclusion.is_bottom() {
        if let Some(last) = premises.pop() {
            conclusion = last.not();
        }
    }
    // A premise equating a term with itself says nothing, and one said before says it again.
    premises.retain(|p| !matches!(equation(p), Some((a, b)) if a == b));
    let mut said: Vec<Formula> = Vec::new();
    premises.retain(|p| {
        let again = said.contains(p);
        said.push(p.clone());
        !again
    });
    (premises, conclusion, var_names)
}

/// The code of the template whose unknown `premise` applies, if it applies one: a contract's
/// signature, a loop's or a call's code, a block's (the entry block's at the signature). A
/// clause keeps no site for each of its atoms, so a premise is placed where its unknown was made.
fn template_span(tcx: TyCtxt<'_>, premise: &Formula, input: &super::Input<'_>) -> Option<Span> {
    let chc::Formula::Atom(chc::Atom {
        pred: chc::Pred::Var(p),
        ..
    }) = premise
    else {
        return None;
    };
    match *input.template_sites.get(p)? {
        TemplateSite::Contract(def) => Some(signature_span(tcx, def)),
        TemplateSite::Block(def, bb) if bb == mir::START_BLOCK => Some(signature_span(tcx, def)),
        TemplateSite::Block(def, bb) | TemplateSite::Code(def, bb) => {
            let def_id = def.to_def_id();
            let body = tcx
                .is_mir_available(def_id)
                .then(|| tcx.optimized_mir(def_id))?;
            super::body::span_in(body, bb, None)
        }
    }
}

/// Whether `span` is in the body of `def`, a block with nothing in it.
fn is_empty_body(tcx: TyCtxt<'_>, def: LocalDefId, span: Option<Span>) -> bool {
    let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
        return false;
    };
    let rustc_hir::ExprKind::Block(block, _) = body.value.kind else {
        return false;
    };
    let within = span.is_some_and(|span| body.value.span.contains(span));
    block.stmts.is_empty() && block.expr.is_none() && within
}

pub fn constraint(
    tcx: TyCtxt<'_>,
    id: chc::ClauseId,
    clause: &chc::Clause,
    names: &Names,
    body: Option<&DefBody<'_>>,
    input: &super::Input<'_>,
) -> Constraint {
    let provenance = Provenance::of(&clause.debug_info);
    let span = provenance.span(tcx);
    let at_return = body.is_some_and(|body| provenance.at_return(body.body));
    let error_span = provenance.error_span(tcx);
    let (kind, annotation) = kind(tcx, clause, &provenance, body, names, input);
    // An empty body (a law's proof by its contract) checks the annotation it is given.
    let span = match (&annotation, provenance.def) {
        (Annotation::Checks(spans), Some(def)) if at_return && is_empty_body(tcx, def, span) => {
            spans.first().copied().or(span)
        }
        _ => span,
    };
    let (premises, conclusion, vars) = render(id, clause, provenance.def, names, body);
    let formula = show(
        &formula::and(premises.clone()).implies(conclusion.clone()),
        names,
    );
    Constraint {
        id,
        span,
        kind,
        premises: premises.iter().map(|p| show(p, names)).collect(),
        premise_spans: premises
            .iter()
            .map(|p| template_span(tcx, p, input))
            .collect(),
        conclusion: show(&conclusion, names),
        formula,
        vars: vars.iter().map(|v| v.as_str().to_owned()).collect(),
        annotation,
        error_span,
    }
}
