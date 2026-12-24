// What one Thrust run says: its report (read by format.ts), the rustc diagnostics on its standard
// error (--error-format=json) and how it ended, as a verdict, diagnostics, hints and the status of
// each function. Nothing here depends on VS Code, so the tests run under plain node.

import * as path from "path";
import { Failure, FunctionLine, Part, parseObject, Premise, Range, refusal, Report, Site, Step, Value, VerdictLine } from "./format";

/// A position for the editor: a file, a 1-based line and a 1-based column in characters, and the
/// end (exclusive) when the span has a width.
export interface Location {
  file: string;
  line: number;
  column: number;
  endLine?: number;
  endColumn?: number;
}

export interface RustcSpan {
  file_name: string;
  line_start: number;
  line_end: number;
  column_start: number;
  column_end: number;
  is_primary: boolean;
  label: string | null;
}

export interface RustcDiagnostic {
  message: string;
  level: string;
  spans: RustcSpan[];
  children: RustcDiagnostic[];
}

export type Verdict = "safe" | "unsafe" | "unknown" | "error";

export interface Outcome {
  verdict: Verdict;
  /// One line saying what decided the verdict.
  detail: string;
}

export interface Related {
  location: Location;
  message: string;
}

export interface Finding {
  location: Location;
  severity: "error" | "warning" | "information";
  message: string;
  related: Related[];
  /// `thrust` locations are relative to the report's root, `rustc` ones to the run's directory.
  source: "thrust" | "rustc";
}

export interface Hint {
  location: Location;
  /// Short text for the end of the line.
  label: string;
  /// The full text, for a hover.
  tooltip: string;
  kind: "inferred" | "fact";
}

/// The location of a report's span; a zero-width span keeps its start only.
export function locationOf(range: Range | null | undefined): Location | undefined {
  if (!range) {
    return undefined;
  }
  const start = headOf(range);
  if (range.end_line === range.line && range.end_column === range.column) {
    return start;
  }
  return { ...start, endLine: range.end_line, endColumn: range.end_column };
}

/// The start of a span only: where a function or a loop is shown without covering it.
function headOf(range: Range): Location {
  return { file: range.file, line: range.line, column: range.column };
}

/// The directory the report's files are relative to: its root, against the run's directory.
export function reportRoot(report: Report, cwd: string): string {
  return path.resolve(cwd, report.header?.root ?? ".");
}

/// Reads rustc's JSON diagnostics from standard error; other lines (a panic, a wrapper's output)
/// are kept as text.
export function parseDiagnostics(stderr: string): { diagnostics: RustcDiagnostic[]; other: string[] } {
  const diagnostics: RustcDiagnostic[] = [];
  const other: string[] = [];
  for (const line of stderr.split("\n")) {
    if (line.trim() === "") {
      continue;
    }
    const object = parseObject(line);
    if (object && typeof object.message === "string" && Array.isArray(object.spans)) {
      diagnostics.push(object as unknown as RustcDiagnostic);
    } else {
      other.push(line);
    }
  }
  return { diagnostics, other };
}

const VERDICTS: Record<string, Verdict> = {
  sat: "safe",
  unsat: "unsafe",
  timeout: "unknown",
  unknown: "unknown",
  error: "error",
};

/// rustc's errors for a refuted obligation or a query without an answer, which the report tells.
const VERIFICATION_ERROR = /^(verification error: |aborting due to )/;

/// The verdict of the run of a file or a crate. `failure` says how a run without success ended
/// (`failureOf`). `safe` takes a run that ended with success and a report read whole whose verdict
/// is `sat`; an error of rustc's own, a crash or an unreadable report is an `error`, but a
/// refutation the report gives stays one.
export function verdictOf(failure: string | undefined, report: Report, diagnostics: RustcDiagnostic[]): Outcome {
  const refused = refusal(report);
  if (refused) {
    return { verdict: "error", detail: refused };
  }
  const errors = diagnostics.filter((d) => d.level === "error").map((d) => d.message);
  const error = errors.find((message) => !VERIFICATION_ERROR.test(message));
  if (!report.verdict) {
    return { verdict: "error", detail: error ?? errors[0] ?? `no verdict in the report, ${failure ?? "though the run ended with success"}` };
  }
  const verdict = VERDICTS[report.verdict.verdict] ?? "error";
  if (verdict !== "unsafe" && error !== undefined) {
    return { verdict: "error", detail: error };
  }
  if (verdict === "safe" && failure !== undefined) {
    return { verdict: "error", detail: `the report is sat, but the run failed: ${failure}` };
  }
  if (verdict === "safe" && report.unparsed.length > 0) {
    return { verdict: "error", detail: `the report is sat, but has lines this extension cannot read (${truncate(report.unparsed[0])})` };
  }
  const detail = partsDetail(report.parts, report.verdict) ?? queryDetail(report.verdict, report.failures.length);
  return { verdict, detail: detail + z3Detail(report) };
}

/// How a run that did not end with success ended: its exit status or signal, and what `output`,
/// its lines other than diagnostics, says of it (`outputError`). Undefined with success.
export function failureOf(exitCode: number | null, signal: string | null, output: string[]): string | undefined {
  if (exitCode === 0) {
    return undefined;
  }
  const said = outputError(output);
  if (exitCode === null && signal === null) {
    return said?.replace(/^error: /, "") ?? "it was not started";
  }
  return `${statusText(exitCode, signal)}${said === undefined ? "" : `: ${said}`}`;
}

/// An exit status or a signal in words; a shell gives a program killed by signal n as 128 + n.
export function statusText(exitCode: number | null, signal: string | null = null): string {
  if (exitCode === null) {
    return signal === null ? "not started" : `killed by ${signal}`;
  }
  return exitCode > 128 ? `exit status ${exitCode} (killed by signal ${exitCode - 128})` : `exit status ${exitCode}`;
}

const OUTPUT_LIMIT = 500;

/// What a program's output says of its failure: a panic's place and message, else the text from
/// the first line that starts with `error`, else the last line.
export function outputError(output: string[]): string | undefined {
  const panic = panicOf(output);
  if (panic !== undefined) {
    return panic;
  }
  const error = output.findIndex((line) => line.startsWith("error"));
  const text = (error < 0 ? output.slice(-1) : output.slice(error)).join("\n");
  return text === "" ? undefined : truncate(text, OUTPUT_LIMIT);
}

/// The panic of a compiler in its output (`thread 'rustc' (17) panicked at src/x.rs:3:5:` and the
/// message on the next line).
export function panicOf(output: string[]): string | undefined {
  const at = output.findIndex((line) => /^thread .* panicked at /.test(line));
  return at < 0 ? undefined : [output[at].replace(/^thread .* panicked at /, "panicked at "), output[at + 1] ?? ""].join(" ").trim();
}

/// A file or a crate of a run, as the verdict of the run counts it.
export interface Judged {
  label: string;
  /// Whether the run reached it.
  checked: boolean;
  outcome: Outcome;
  functions: FunctionResult[];
}

/// The verdict of a run over all it was asked to check: the worst of theirs. `safe` takes all of
/// them to be, some function verified, and the run to have ended with success; `failure` is the
/// outcome of one that did not, which decides where no checked one tells why.
export function runOutcome(all: Judged[], failure: Outcome | undefined): Outcome {
  const lines = all.map((j) => {
    const text = `${j.outcome.detail}${j.functions.length > 0 ? `; ${coverage(j.functions)}` : ""}`;
    return all.length === 1 ? text : `${j.label}: ${j.outcome.verdict} (${text})`;
  });
  const detail = lines.join("\n");
  const has = (verdict: Verdict) => all.some((j) => j.checked && j.outcome.verdict === verdict);
  const worst = (["unsafe", "error", "unknown"] as const).find(has);
  if (worst) {
    return { verdict: worst, detail };
  }
  if (failure) {
    return { verdict: failure.verdict, detail: `${failure.detail}\n${detail}`.trim() };
  }
  if (all.some((j) => j.outcome.verdict !== "safe")) {
    return { verdict: "unknown", detail };
  }
  if (!all.some((j) => verifies(j.functions))) {
    return { verdict: "unknown", detail: `no function was verified\n${detail}`.trim() };
  }
  return { verdict: "safe", detail };
}

/// Whether some function passed.
export function verifies(functions: FunctionResult[]): boolean {
  return functions.some((f) => f.status === "pass");
}

/// How many functions passed, and how many were not checked for which reason (`1 of 2 functions
/// verified, 1 never entered`).
export function coverage(functions: FunctionResult[]): string {
  const passed = functions.filter((f) => f.status === "pass").length;
  const noun = functions.length === 1 ? "function" : "functions";
  const count = passed === functions.length ? `${passed}` : `${passed} of ${functions.length}`;
  return [`${count} ${noun} verified`, notChecked(functions)].filter((text) => text !== "").join(", ");
}

/// How many functions were not checked, by what keeps them from it (`1 never entered, 2 trusted`).
export function notChecked(functions: FunctionResult[]): string {
  const kinds = new Map<string, number>();
  for (const f of functions) {
    if (f.notChecked !== undefined) {
      kinds.set(f.notChecked, (kinds.get(f.notChecked) ?? 0) + 1);
    }
  }
  return [...kinds].map(([kind, n]) => `${n} ${kind}`).join(", ");
}

/// What z3 answered where the solver refuted, when it disagrees or gave no run.
function z3Detail(report: Report): string {
  const answers = [report.verdict?.z3_answer, ...report.parts.map((p) => p.z3_answer)].filter((a): a is string => !!a);
  return answers.length > 0 ? `; z3 answered ${answers.join(", ")}` : "";
}

function queryDetail(line: VerdictLine, failures: number): string {
  if (line.verdict !== "unsat") {
    return `the solver answered ${line.message ?? line.verdict}`;
  }
  return failures > 0 ? `refuted, ${line.refutations}; other obligations may fail too` : `refuted; ${noFailureText(line.no_failure)}`;
}

/// Why a refuted query or part shows no failing obligation, as Thrust's own note words it.
function noFailureText(why: string | null): string {
  return `no failing obligation to show${why === null ? "" : `: ${why}`}`;
}

function partsDetail(parts: Part[], line: VerdictLine): string | undefined {
  if (parts.length === 0) {
    return undefined;
  }
  const count = (verdict: string) => parts.filter((p) => p.verdict === verdict).length;
  const cached = parts.filter((p) => p.cached).length;
  const failed = parts.length - count("sat") - count("unsat");
  const answered = line.message ? ` (${line.message})` : "";
  const others = failed > 0 ? `, ${failed} without an answer${answered}` : "";
  const noun = parts.length === 1 ? "part" : "parts";
  return `${parts.length} ${noun}: ${count("sat")} sat, ${count("unsat")} unsat${others}; ${cached} from the cache`;
}

/// The diagnostics of a run: a refuted obligation at its span, with the annotation it checks, the
/// written contracts it assumes and the run reaching it as related information; a part that is
/// not `sat` and has no refutation at the start of each of its functions; rustc's own diagnostics
/// that have a span. rustc's `verification error` is left out when the report is read, as the
/// report places the same failure with more. Where none of these tells an outcome other than
/// `safe` (a crash, a report that cannot be read), the outcome is one of its own at `fallback`,
/// which also takes what has no span.
export function findings(report: Report, diagnostics: RustcDiagnostic[], outcome: Outcome, fallback: Location): Finding[] {
  const readable = report.verdict !== undefined && refusal(report) === undefined;
  const result = readable ? reportFindings(report, fallback) : [];
  for (const diagnostic of diagnostics) {
    if (readable && VERIFICATION_ERROR.test(diagnostic.message)) {
      continue;
    }
    const finding = rustcFinding(diagnostic);
    if (finding) {
      result.push(finding);
    }
  }
  const told = result.some((f) => f.source === "thrust" || (outcome.verdict === "error" && f.severity === "error"));
  if (!told && outcome.verdict !== "safe") {
    result.push({
      location: fallback,
      severity: outcome.verdict === "unknown" ? "warning" : "error",
      message: `Thrust: ${outcome.verdict} (${outcome.detail})`,
      related: [],
      source: "thrust",
    });
  }
  return result;
}

function reportFindings(report: Report, fallback: Location): Finding[] {
  const parts = new Map(report.parts.map((p) => [p.id, p]));
  const result = report.failures.map((f) => failureFinding(f, f.part === null ? undefined : parts.get(f.part), report.sites, fallback));
  const refuted = new Set(report.failures.map((f) => f.part));
  for (const part of report.parts.filter((p) => p.verdict !== "sat" && !refuted.has(p.id))) {
    result.push(...partFindings(part));
  }
  result.push(...unansweredFindings(report.verdict));
  return result;
}

/// A whole query without an answer, at the start of each of the functions its clauses come from.
function unansweredFindings(line: VerdictLine | undefined): Finding[] {
  if (!line || line.verdict === "sat" || line.verdict === "unsat" || !line.functions) {
    return [];
  }
  const message = `Thrust: ${line.message ?? line.verdict} for the query of ${line.functions.map((f) => `\`${f.fn}\``).join(", ")}`;
  return line.functions.map((f) => ({ location: headOf(f.span), severity: "warning" as const, message, related: [], source: "thrust" as const }));
}

function failureFinding(failure: Failure, part: Part | undefined, sites: Site[], fallback: Location): Finding {
  const where = failure.fn ? ` in \`${failure.fn}\`` : "";
  const lines = [`refuted: ${failure.obligation ?? "obligation"}${where}${part ? `, ${partName(part)}` : ""}`];
  if (failure.values.length > 0) {
    lines.push(`where it fails: ${formatValues(failure.values)}`);
  }
  if (failure.conclusion !== null) {
    lines.push(`${failure.constraint}: ${formatConstraint(failure.premises ?? [], failure.conclusion)}`);
  }
  if (failure.by_elimination) {
    // As Thrust's own note words it.
    lines.push("found by elimination: the solver satisfies every other obligation on its own, and does not decide this one");
  }
  if (failure.no_run !== null) {
    lines.push(`no values or run to show: ${failure.no_run}`);
  }
  if (failure.run_by_z3) {
    lines.push("the run is z3's, as the solver refuted the query without one");
  }
  if (failure.inferred.length > 0) {
    lines.push(`it goes through the contract inferred for ${failure.inferred.map((f) => `\`${f}\``).join(", ")}`);
  }
  return {
    location: locationOf(failure.span) ?? fallback,
    severity: "error",
    message: lines.join("\n"),
    related: [
      ...annotationRelated(failure),
      ...assumesRelated(failure),
      ...premiseRelated(failure),
      ...runRelated(failure),
      ...inferredRelated(failure, sites),
    ],
    source: "thrust",
  };
}

function partName(part: Part): string {
  return `part ${part.id} (${part.functions.map((f) => `\`${f.fn}\``).join(", ")})`;
}

function annotationRelated(failure: Failure): Related[] {
  return failure.annotation.map((range) => ({ location: locationOf(range) ?? headOf(range), message: "the annotation it checks" }));
}

function assumesRelated(failure: Failure): Related[] {
  return failure.assumes.map((a) => ({
    location: locationOf(a.span) ?? headOf(a.span),
    message: `it assumes the written contract of \`${a.fn}\``,
  }));
}

/// Each premise of the refuted constraint at the code it was made at, when the report gives it.
function premiseRelated(failure: Failure): Related[] {
  return (failure.premises ?? []).flatMap((p) => (p.span ? [{ location: headOf(p.span), message: `premise: ${p.text}` }] : []));
}

/// Each fact of the run at the start of the constraint it was derived by.
function runRelated(failure: Failure): Related[] {
  return failure.run.flatMap((step) =>
    step.span ? [{ location: headOf(step.span), message: `${step.fact}   [${step.via ?? "?"} ${step.obligation ?? ""}]` }] : [],
  );
}

function inferredRelated(failure: Failure, sites: Site[]): Related[] {
  return failure.inferred.flatMap((fn) => {
    const site = sites.find((s) => s.fn === fn && s.site === "contract");
    return site ? [{ location: headOf(site.span), message: `contract inferred for \`${fn}\`: ${site.inferred ?? site.template}` }] : [];
  });
}

/// A part that is not `sat` and has no refutation (a timeout, or a refuted part whose second run
/// gave none), at the start of each of its functions.
function partFindings(part: Part): Finding[] {
  const severity = part.verdict === "unsat" ? ("error" as const) : ("warning" as const);
  const why = part.verdict === "unsat" ? noFailureText(part.no_failure) : "no refutation";
  const message = `Thrust: ${part.message ?? part.verdict} in ${partName(part)}; ${why}`;
  const goals = part.goals.flatMap((goal) => goalLocation(goal) ?? []);
  const locations = goals.length > 0 ? goals : part.functions.map((f) => headOf(f.span));
  return locations.map((location) => ({ location, severity, message, related: [], source: "thrust" as const }));
}

/// The position of a part's goal, `file:line:col`, with ` (function)` after one that is at no code
/// of a body.
function goalLocation(goal: string): Location | undefined {
  const match = /^(.*):(\d+):(\d+)( \(function\))?$/.exec(goal);
  return match ? { file: match[1], line: Number(match[2]), column: Number(match[3]) } : undefined;
}

function rustcFinding(diagnostic: RustcDiagnostic): Finding | undefined {
  const primary = diagnostic.spans.find((s) => s.is_primary);
  if (!primary || (diagnostic.level !== "error" && diagnostic.level !== "warning")) {
    return undefined;
  }
  const notes = diagnostic.children.filter((c) => c.spans.length === 0).map((c) => `${c.level}: ${c.message}`);
  const related = diagnostic.spans
    .filter((s) => s !== primary && s.label)
    .map((s) => ({ location: rustcLocation(s), message: s.label ?? "" }))
    .concat(
      diagnostic.children.flatMap((c) =>
        c.spans.map((s) => ({ location: rustcLocation(s), message: `${c.level}: ${c.message}` })),
      ),
    );
  return {
    location: rustcLocation(primary),
    severity: diagnostic.level === "error" ? "error" : "warning",
    message: [diagnostic.message, ...(primary.label ? [primary.label] : []), ...notes].join("\n"),
    related,
    source: "rustc",
  };
}

function rustcLocation(span: RustcSpan): Location {
  return {
    file: span.file_name,
    line: span.line_start,
    column: span.column_start,
    endLine: span.line_end,
    endColumn: span.column_end,
  };
}

const LABEL_LIMIT = 100;

/// The inlay hints of a run: the inferred contract of each function and invariant of each loop at
/// its span, and, for each refuted obligation, its values and the facts of the run at the code
/// that derived them.
export function hints(report: Report): Hint[] {
  if (refusal(report)) {
    return [];
  }
  const result = report.sites.flatMap(siteHint);
  for (const failure of report.failures) {
    result.push(...failureHints(failure));
  }
  return result;
}

function siteHint(site: Site): Hint[] {
  if (site.inferred === null || (site.site !== "contract" && site.site !== "loop")) {
    return [];
  }
  const what = site.site === "contract" ? "inferred contract" : "inferred invariant";
  const tooltip = [`${what} of \`${site.fn}\`:`, "", site.inferred, "", "template:", site.template]
    .concat(site.solution ? ["", "solution:", ...site.solution] : [])
    .join("\n");
  return [{ location: headOf(site.span), label: truncate(`${what}: ${site.inferred}`), tooltip, kind: "inferred" }];
}

/// One hint per line: the values where the obligation fails, and the facts derived by the
/// constraints of that line, each unknown's arguments by variable with their values latest first
/// (`i = 2 ← 1 ← 0`).
function failureHints(failure: Failure): Hint[] {
  const byLine = new Map<string, { location: Location; fails?: string; steps: Step[] }>();
  const entry = (location: Location) => {
    const key = `${location.file}:${location.line}`;
    const found = byLine.get(key) ?? { location, steps: [] };
    byLine.set(key, found);
    return found;
  };
  if (failure.span && failure.values.length > 0) {
    entry(headOf(failure.span)).fails = `fails with ${formatValues(failure.values)}`;
  }
  for (const step of failure.run) {
    if (step.span) {
      entry(headOf(step.span)).steps.push(step);
    }
  }
  return [...byLine.values()].map(({ location, fails, steps }) => {
    const segments = (fails ? [fails] : []).concat(byPred(steps).map(stepsLabel));
    const facts = (fails ? [fails] : []).concat(steps.map((s) => s.fact));
    return {
      location,
      label: truncate(segments.join("; ")),
      tooltip: [`counterexample of ${failure.constraint} (${failure.obligation ?? "obligation"}):`, "", ...facts].join("\n"),
      kind: "fact" as const,
    };
  });
}

/// The steps grouped by their unknown, in the order the unknowns first occur.
function byPred(steps: Step[]): Step[][] {
  const groups = new Map<string, Step[]>();
  for (const step of steps) {
    groups.set(step.pred, [...(groups.get(step.pred) ?? []), step]);
  }
  return [...groups.values()];
}

/// The steps of one unknown, each variable once with its values in the steps' order, a value
/// repeated in the next step said once; the fact itself when the program names no argument.
function stepsLabel(steps: Step[]): string {
  const values = new Map<string, string[]>();
  for (const step of steps) {
    for (const arg of step.args) {
      const seen = values.get(arg.name) ?? [];
      if (seen[seen.length - 1] !== arg.value) {
        seen.push(arg.value);
      }
      values.set(arg.name, seen);
    }
  }
  if (values.size === 0) {
    return steps.map((s) => s.fact).join("  ←  ");
  }
  return [...values].map(([name, seen]) => `${name} = ${seen.join(" ← ")}`).join(", ");
}

export function formatValues(values: Value[]): string {
  return values.map((v) => `${v.name} = ${v.value}`).join(", ");
}

export function formatConstraint(premises: Premise[], conclusion: string): string {
  return premises.length === 0 ? conclusion : `(${premises.map((p) => p.text).join(" ∧ ")}) ==> ${conclusion}`;
}

function truncate(text: string, limit = LABEL_LIMIT): string {
  return text.length <= limit ? text : `${text.slice(0, limit - 1)}…`;
}

/// The location with its file resolved against `base`.
export function resolveLocation(location: Location, base: string): Location {
  return { ...location, file: path.resolve(base, location.file) };
}

/// The finding and its related information with their files resolved: Thrust's against the
/// report's root, rustc's against the run's directory.
export function resolveFinding(finding: Finding, root: string, cwd: string): Finding {
  const base = finding.source === "thrust" ? root : cwd;
  return {
    ...finding,
    location: resolveLocation(finding.location, base),
    related: finding.related.map((r) => ({ ...r, location: resolveLocation(r.location, base) })),
  };
}

/// The 1-based UTF-16 column, as VS Code counts, of the 1-based column in characters, as Thrust
/// and rustc count, on the line `text`.
export function utf16Column(text: string, column: number): number {
  return Array.from(text).slice(0, Math.max(column - 1, 0)).join("").length + 1;
}

/// What a run says of one function: `pass` when its body was checked, something analyzed enters it
/// and its query or parts are `sat`, `fail` when an obligation of it is refuted, `unknown` when its
/// body was checked without either (no answer, or a refutation elsewhere), `not_checked` when its
/// body was not checked (trusted, outside the selection, not analyzed), with the reason, or
/// nothing analyzed enters it, so that no obligation in it was decided.
export type Status = "pass" | "fail" | "unknown" | "not_checked";

export interface FunctionResult {
  /// The function as the report names it (`Pair::twice`, `<Pair as Scale>::scale`).
  fn: string;
  /// The whole function, from its `fn` line.
  span: Range | null;
  status: Status;
  /// Why, in one line.
  message: string;
  /// What a function not checked counts as (`never entered`, `trusted`, `not analyzed`).
  notChecked?: string;
  /// The refutations of its obligations.
  failures: Failure[];
}

/// The status of each function of the report's `function` lines, in their order. A function
/// passes only when its body is `checked` and entered, with the verdict `sat`; a refutation is its
/// own when its span lies in the function and in no other function inside it, a closure's counting
/// for the functions around it too.
export function functionResults(report: Report): FunctionResult[] {
  if (refusal(report) || !report.verdict) {
    return [];
  }
  const owned = new Map<FunctionLine, Failure[]>();
  for (const failure of report.failures) {
    for (const owner of ownersOf(report.functions, failure)) {
      owned.set(owner, [...(owned.get(owner) ?? []), failure]);
    }
  }
  // A function holding another that owns a refutation: refuted inside it.
  const refutedInside = (f: FunctionLine) =>
    report.functions.some((g) => g !== f && (owned.get(g)?.length ?? 0) > 0 && contains(f.span, g.span)) ||
    report.failures.some((x) => x.span !== null && contains(f.span, x.span));
  return report.functions.map((f) => functionResult(report, f, owned.get(f) ?? [], refutedInside(f)));
}

/// The functions a refutation is of: the innermost function holding its span, or, when no
/// function holds it (no span, a span in a macro's or the injected std.rs), the function it names;
/// and when that is a closure, the functions around it up to the first that is not.
function ownersOf(functions: FunctionLine[], failure: Failure): FunctionLine[] {
  const span = failure.span;
  const holding = span ? functions.filter((f) => contains(f.span, span)) : [];
  const named = functions.filter((f) => f.fn === failure.fn);
  const innermost = (holding.length > 0 ? holding : named).sort((a, b) => size(a.span) - size(b.span))[0];
  if (!innermost) {
    return [];
  }
  const around = functions.filter((f) => contains(f.span, innermost.span)).sort((a, b) => size(a.span) - size(b.span));
  const owners: FunctionLine[] = [];
  for (const f of around) {
    owners.push(f);
    if (!lastSegment(f.fn).startsWith("{closure")) {
      break;
    }
  }
  return owners;
}

function functionResult(report: Report, f: FunctionLine, failures: Failure[], refutedInside: boolean): FunctionResult {
  const result = { fn: f.fn, span: f.span, failures };
  if (failures.length > 0) {
    return { ...result, status: "fail", message: failures.map(failureLine).join("\n") };
  }
  if (f.body !== "checked") {
    const body = f.body.replace(/_/g, " ");
    return { ...result, status: "not_checked", notChecked: body, message: f.reason ? `${body}: ${f.reason}` : body };
  }
  const where = f.parts ? ` in ${f.parts.length === 1 ? "part" : "parts"} ${f.parts.join(", ")}` : "";
  if (f.verdict === "sat" && refutedInside) {
    return { ...result, status: "unknown", message: `checked${where} (sat), but a function defined inside it is refuted` };
  }
  if (f.entered === false) {
    const message = "never entered: nothing analyzed runs it, so no obligation in it was decided";
    return { ...result, status: "not_checked", notChecked: "never entered", message };
  }
  if (f.verdict === "sat" && f.entered === true) {
    const assumes = f.assumes?.length ?? 0;
    const unchecked = assumes > 0 ? `, with ${assumes} \`assume!\` taken unchecked` : "";
    return { ...result, status: "pass", message: `checked${where} (sat)${unchecked}` };
  }
  return { ...result, status: "unknown", message: `checked${where} (${f.verdict ?? "no verdict"})${unknownWhy(report, f)}` };
}

function unknownWhy(report: Report, f: FunctionLine): string {
  const parts = report.parts.filter((p) => f.parts?.includes(p.id));
  const queries = f.parts ? parts : [report.verdict];
  if (f.verdict !== "unsat") {
    const answered = queries.flatMap((q) => q?.message ?? []);
    return answered.length > 0 ? `: ${answered.join(", ")}` : "";
  }
  if (!report.failures.some((x) => f.parts === null || (x.part !== null && f.parts.includes(x.part)))) {
    return `: ${noFailureText(queries.flatMap((q) => q?.no_failure ?? [])[0] ?? null)}`;
  }
  return f.parts ? ": refuted at another function of its part" : ": refuted at another function; split the run (THRUST_SPLIT) to decide each";
}

function contains(outer: Range, inner: Range): boolean {
  if (outer.file !== inner.file) {
    return false;
  }
  const before = (a: [number, number], b: [number, number]) => a[0] < b[0] || (a[0] === b[0] && a[1] <= b[1]);
  return before([outer.line, outer.column], [inner.line, inner.column]) && before([inner.end_line, inner.end_column], [outer.end_line, outer.end_column]);
}

function size(range: Range): number {
  return (range.end_line - range.line) * 100000 + (range.end_column - range.column);
}

/// A refutation in one line, for its function's status.
export function failureLine(failure: Failure): string {
  const values = failure.values.length > 0 ? ` with ${formatValues(failure.values)}` : "";
  const elimination = failure.by_elimination ? ", found by elimination" : "";
  return `refuted: ${failure.obligation ?? "obligation"}${values}${elimination}`;
}

/// A function's place in its file, as the extension reads it from the text: its name, the lines
/// it spans from its first attribute, and the line of its `fn` keyword.
export interface FnLines {
  name: string;
  line: number;
  fnLine: number;
  endLine: number;
}

/// The status of the function `fn` of `file` (relative to the report's root) in a run of that
/// function only (`THRUST_VERIFY_ONLY`): that of the report's `function` line of its name whose
/// span starts at its `fn` line. Without one (a function not compiled, `cfg`), it is undecided.
export function statusWithin(report: Report, file: string, fn: FnLines): FunctionResult | undefined {
  if (refusal(report) || !report.verdict) {
    return undefined;
  }
  const own = functionResults(report).find(
    (r) => r.span?.file === file && r.span.line === fn.fnLine && lastSegment(r.fn) === fn.name,
  );
  return (
    own ?? {
      fn: fn.name,
      span: null,
      failures: [],
      status: "unknown",
      message: `the report has no function \`${fn.name}\` at line ${fn.fnLine}: not compiled?`,
    }
  );
}

/// The last segment of a function's name as the report gives it (`scale` of
/// `<Pair as Scale>::scale`).
export function lastSegment(fn: string): string {
  const at = fn.lastIndexOf("::");
  return at < 0 ? fn : fn.slice(at + 2);
}
