// The format of Thrust's report as JSON lines (THRUST_REPORT_FORMAT=json, src/report/json.rs):
// the fields of each kind of line, once, as data. The TypeScript types are derived from it, a
// line read is checked against it, and the tests compare it with captured reports. Nothing here
// depends on VS Code.

/// The version of the report this file reads, the `version` of its first line.
export const REPORT_VERSION = 4;

/// The shape of a JSON value: `optional` a field that may be left out.
export type Shape =
  | "string"
  | "number"
  | "boolean"
  | { readonly nullable: Shape }
  | { readonly optional: Shape }
  | { readonly list: Shape }
  | { readonly fields: { readonly [name: string]: Shape } };

/// The type of the values of a shape.
type Of<S> = S extends "string"
  ? string
  : S extends "number"
    ? number
    : S extends "boolean"
      ? boolean
      : S extends { readonly nullable: infer T }
        ? Of<T> | null
        : S extends { readonly optional: infer T }
          ? Of<T> | undefined
          : S extends { readonly list: infer T }
            ? Of<T>[]
            : S extends { readonly fields: infer F }
              ? { -readonly [K in keyof F]: Of<F[K]> }
              : never;

/// How a span's columns count: from `base`, in `unit`, `end_column` after the last (`exclusive`).
const columns = { fields: { base: "number", unit: "string", end: "string" } } as const;

/// 1-based lines and columns in characters, `end_column` after the last character, the file
/// relative to the report's root.
const range = {
  fields: { file: "string", line: "number", column: "number", end_line: "number", end_column: "number" },
} as const;

const fnSpan = { fields: { fn: "string", span: range } } as const;

/// A function a body can make run, with its definition unless outside the crate.
const callee = { fields: { fn: "string", span: { nullable: range } } } as const;

/// A premise of a constraint, at the code it was made at when the clause tells it.
const premise = { fields: { text: "string", span: { nullable: range } } } as const;

const value = { fields: { name: "string", value: "string" } } as const;

const step = {
  fields: {
    depth: "number",
    fact: "string",
    via: { nullable: "string" },
    obligation: { nullable: "string" },
    span: { nullable: range },
    /// The fact's unknown, and the arguments the program names with their values.
    pred: "string",
    args: { list: value },
  },
} as const;

/// The first line: the format's version, the directory relative files are in, how columns count.
const header = { fields: { version: "number", root: "string", columns } } as const;

const verdict = {
  fields: {
    /// `sat`, `unsat`, `timeout`, `unknown` or `error`.
    verdict: "string",
    /// `one per query` or `one per part`: how many obligations a failure is refuted at.
    refutations: "string",
    /// What the solver answered when it is neither `sat` nor `unsat` (`Timeout(30s)`), for a
    /// query solved in parts the first such part's (`part 1: Timeout(30s)`); null otherwise.
    message: { nullable: "string" },
    /// Of a whole query without an answer, the functions its clauses come from.
    functions: { nullable: { list: fnSpan } },
    /// What z3 answered for the query the solver refuted, when asked (`sat`: they disagree).
    z3_answer: { nullable: "string" },
    /// Why the whole query, refuted, has no failure line.
    no_failure: { nullable: "string" },
  },
} as const;

const part = {
  fields: {
    id: "number",
    clauses: "number",
    functions: { list: fnSpan },
    /// Where each goal the part checks is (`file:line:col`, with ` (function)` after one at no
    /// code of a body), when the goals are solved apart (THRUST_SPLIT_GOALS); empty otherwise.
    goals: { list: "string" },
    verdict: "string",
    /// What the solver answered for the part when it is neither `sat` nor `unsat`; null otherwise.
    message: { nullable: "string" },
    cached: "boolean",
    z3_answer: { nullable: "string" },
    /// Why the part, refuted, has no failure line.
    no_failure: { nullable: "string" },
  },
} as const;

/// What the analysis did with the body of a function of the crate.
const fn = {
  fields: {
    fn: "string",
    /// The whole function, from its `fn` line.
    span: range,
    /// `checked`, `trusted`, `unselected` or `not_analyzed`.
    body: "string",
    /// Why the body is not checked.
    reason: { nullable: "string" },
    /// Of a checked body when split, the parts its clauses are in.
    parts: { nullable: { list: "number" } },
    /// Of a checked body, the verdict of the query or of its parts.
    verdict: { nullable: "string" },
    /// Of a checked body, whether anything analyzed enters it: `false` when no obligation in it
    /// was decided.
    entered: { nullable: "boolean" },
    /// The `assume!`s in a checked body, left out when there is none.
    assumes: { optional: { list: range } },
    calls: { list: callee },
  },
} as const;

const site = {
  fields: {
    fn: "string",
    /// `contract`, `loop` or a block (`bb3`).
    site: "string",
    span: range,
    over: "string",
    template: "string",
    preds: { list: { fields: { name: "string", args: { list: { nullable: "string" } } } } },
    solution: { nullable: { list: "string" } },
    inferred: { nullable: "string" },
  },
} as const;

const failure = {
  fields: {
    part: { nullable: "number" },
    constraint: "string",
    fn: { nullable: "string" },
    span: { nullable: range },
    obligation: { nullable: "string" },
    premises: { nullable: { list: premise } },
    conclusion: { nullable: "string" },
    run: { list: step },
    /// Whether the run is z3's, asked of a query the solver refuted without one.
    run_by_z3: "boolean",
    /// Why there is no run and no value, when the solver gives no refutation.
    no_run: { nullable: "string" },
    /// Whether the obligation is only known as the one the solver does not decide on its own, the
    /// others being satisfied.
    by_elimination: "boolean",
    truncated: "boolean",
    values: { list: value },
    /// The functions whose inferred contract the run goes through.
    inferred: { list: "string" },
    /// The written annotations the refuted obligation checks.
    annotation: { list: range },
    /// The functions whose written `ensures` the run assumes at a call, at that annotation.
    assumes: { list: fnSpan },
    /// What the refutation shows of the program, with THRUST_REPORT_OUTCOME: `program_fails`,
    /// `function_fails`, `contract_broken` or `not_proved`, what it then rests on that may hold of no
    /// run, the checks before the obligation a failing run may panic at instead, and the call it
    /// starts from, as Rust code.
    outcome: {
      optional: {
        fields: {
          conclusion: "string",
          rests_on: {
            list: { fields: { what: "string", span: { nullable: range }, annotation: "boolean" } },
          },
          checks_before: {
            list: { fields: { what: "string", span: { nullable: range }, annotation: "boolean" } },
          },
          start: { nullable: { fields: { fn: "string", call: "string" } } },
        },
      },
    },
  },
} as const;

/// The lines of a report by their `kind`: all of THRUST_REPORT=1.
export const LINES = { report: header, verdict, part, function: fn, site, failure } as const;

export type Columns = Of<typeof columns>;
export type Range = Of<typeof range>;
export type FnSpan = Of<typeof fnSpan>;
export type Premise = Of<typeof premise>;
export type Value = Of<typeof value>;
export type Step = Of<typeof step>;
export type Header = Of<typeof header>;
export type VerdictLine = Of<typeof verdict>;
export type Part = Of<typeof part>;
export type FunctionLine = Of<typeof fn>;
export type Site = Of<typeof site>;
export type Failure = Of<typeof failure>;

/// How the spans' columns count, as the header states it; the only convention this file reads.
export const COLUMNS: Columns = { base: 1, unit: "char", end: "exclusive" };

export interface Report {
  header?: Header;
  verdict?: VerdictLine;
  parts: Part[];
  functions: FunctionLine[];
  failures: Failure[];
  sites: Site[];
  /// Lines that are not a JSON object of a known kind: a report cut short, or a format this file
  /// does not read.
  unparsed: string[];
  /// The first field missing, or of another type than `LINES` gives it (`function.entered`), of
  /// each line that has one; such a line is not in the lists above.
  misfits: string[];
}

/// Reads the report's JSON lines.
export function parseReport(text: string): Report {
  const report: Report = { parts: [], functions: [], failures: [], sites: [], unparsed: [], misfits: [] };
  for (const line of text.split("\n").filter((l) => l.trim() !== "")) {
    const object = parseObject(line);
    if (!isKind(object?.kind)) {
      report.unparsed.push(line);
      continue;
    }
    const wrong = misfit(object, LINES[object.kind], object.kind);
    if (wrong !== undefined) {
      report.misfits.push(wrong);
    }
    // The header even so: its version says more than the field another version does not have.
    if (wrong === undefined || object.kind === "report") {
      addLine(report, object.kind, object);
    }
  }
  return report;
}

function isKind(kind: unknown): kind is keyof typeof LINES {
  return typeof kind === "string" && Object.prototype.hasOwnProperty.call(LINES, kind);
}

/// The JSON object `line` is, or undefined.
export function parseObject(line: string): Record<string, unknown> | undefined {
  try {
    const value: unknown = JSON.parse(line);
    return typeof value === "object" && value !== null ? (value as Record<string, unknown>) : undefined;
  } catch {
    return undefined;
  }
}

/// Where `value`, at the path `at`, first differs from the shape: a field it does not have, or of
/// another type. Fields the shape does not name are no difference.
function misfit(value: unknown, shape: Shape, at: string): string | undefined {
  if (typeof shape === "string") {
    return typeof value === shape ? undefined : at;
  }
  if ("nullable" in shape) {
    return value === null ? undefined : misfit(value, shape.nullable, at);
  }
  if ("optional" in shape) {
    return value === undefined ? undefined : misfit(value, shape.optional, at);
  }
  if ("list" in shape) {
    return Array.isArray(value) ? firstOf(value, (item) => misfit(item, shape.list, `${at}[]`)) : at;
  }
  if (typeof value !== "object" || value === null) {
    return at;
  }
  const object = value as Record<string, unknown>;
  return firstOf(Object.entries(shape.fields), ([name, field]) => misfit(object[name], field, `${at}.${name}`));
}

function firstOf<T, U>(items: readonly T[], f: (item: T) => U | undefined): U | undefined {
  for (const item of items) {
    const found = f(item);
    if (found !== undefined) {
      return found;
    }
  }
  return undefined;
}

/// Adds a line of `kind` whose fields `misfit` found as `LINES` gives them.
function addLine(report: Report, kind: keyof typeof LINES, object: unknown): void {
  switch (kind) {
    case "report":
      report.header = object as Header;
      return;
    case "verdict":
      report.verdict = object as VerdictLine;
      return;
    case "part":
      report.parts.push(object as Part);
      return;
    case "function":
      report.functions.push(object as FunctionLine);
      return;
    case "failure":
      report.failures.push(object as Failure);
      return;
    case "site":
      report.sites.push(object as Site);
      return;
  }
}

/// Why the report cannot be read, if it cannot: it has lines but no header (a Thrust before the
/// header), a version other than the one read here, columns counted otherwise, or a line without a
/// field this file reads. An empty report (a run that stopped before writing one) is no refusal.
export function refusal(report: Report): string | undefined {
  if (report.header) {
    return headerRefusal(report.header) ?? misfitRefusal(report.misfits);
  }
  const lines =
    report.parts.length +
    report.functions.length +
    report.failures.length +
    report.sites.length +
    report.unparsed.length +
    report.misfits.length;
  return lines > 0 || report.verdict
    ? `the report has no header line (a Thrust older than report version ${REPORT_VERSION})`
    : undefined;
}

function headerRefusal(header: Header): string | undefined {
  if (header.version !== REPORT_VERSION) {
    return `the report is of version ${header.version}; this extension reads version ${REPORT_VERSION}`;
  }
  const columns = header.columns;
  if (columns?.base !== COLUMNS.base || columns.unit !== COLUMNS.unit || columns.end !== COLUMNS.end) {
    return `the report counts columns as ${JSON.stringify(columns)}; this extension reads ${JSON.stringify(COLUMNS)}`;
  }
  return undefined;
}

function misfitRefusal(misfits: string[]): string | undefined {
  return misfits.length > 0
    ? `the report has no \`${misfits[0]}\` as this extension reads it: Thrust and the extension are not of one version`
    : undefined;
}
