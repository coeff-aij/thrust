// The VS Code side: runs Thrust on a Rust file, or with `cargo check` on the cargo workspace the
// file belongs to (on command, on save, for one function from a code lens or from the Testing
// view), and shows the run's findings as diagnostics, its inferred contracts and counterexample
// facts as inlay hints and hovers, the status of each function in the Testing view and the
// verdict in the status bar.

import * as fs from "fs";
import * as path from "path";
import * as vscode from "vscode";
import * as cargo from "./cargo";
import * as format from "./format";
import * as items from "./items";
import * as report from "./report";
import { run, RunConfig } from "./runner";

export function activate(context: vscode.ExtensionContext): void {
  const wrapper = context.asAbsolutePath(path.join("bin", "thrust-rustc-cargo"));
  makeExecutable(wrapper);
  const thrust = new Thrust(wrapper);
  context.subscriptions.push(
    thrust,
    // The commands end with the run, so that a caller can wait for its results.
    vscode.commands.registerCommand("thrust.verifyFile", async () => {
      const document = vscode.window.activeTextEditor?.document;
      if (document?.languageId !== "rust") {
        vscode.window.showWarningMessage("Thrust: the active editor holds no Rust file.");
        return;
      }
      return thrust.verify(document);
    }),
    vscode.commands.registerCommand("thrust.verifyFunction", async (uri: string, fn: items.FnItem) => {
      return thrust.verify(await vscode.workspace.openTextDocument(vscode.Uri.parse(uri)), fn);
    }),
    vscode.commands.registerCommand("thrust.showOutput", () => thrust.output.show()),
    vscode.workspace.onDidSaveTextDocument((document) => {
      if (document.languageId !== "rust") {
        return;
      }
      thrust.invalidateFile(document.uri.fsPath);
      if (settings(document).get<boolean>("verifyOnSave", true)) {
        void thrust.verify(document);
      }
    }),
    vscode.languages.registerInlayHintsProvider({ language: "rust" }, thrust),
    vscode.languages.registerHoverProvider({ language: "rust" }, thrust),
    vscode.languages.registerCodeLensProvider({ language: "rust" }, thrust),
  );
}

export function deactivate(): void {}

/// cargo runs the wrapper as RUSTC; an installed package need not keep its mode. Where it cannot
/// be changed, single files still run, and a run of a workspace fails with cargo's reason.
function makeExecutable(file: string): void {
  try {
    fs.accessSync(file, fs.constants.X_OK);
  } catch {
    try {
      fs.chmodSync(file, 0o755);
    } catch {
      // Installed read-only.
    }
  }
}

function settings(document: vscode.TextDocument): vscode.WorkspaceConfiguration {
  return vscode.workspace.getConfiguration("thrust", document.uri);
}

function folderOf(document: vscode.TextDocument): string {
  return vscode.workspace.getWorkspaceFolder(document.uri)?.uri.fsPath ?? path.dirname(document.uri.fsPath);
}

function runConfig(document: vscode.TextDocument): cargo.CargoConfig {
  const config = settings(document);
  const cacheDir = config.get<string>("cacheDir", "");
  return {
    command: config.get<string[]>("command", ["thrust-rustc"]),
    extraArgs: config.get<string[]>("extraArgs", []),
    env: config.get<Record<string, string>>("env", {}),
    split: config.get<number>("split", 0),
    splitGoals: config.get<boolean>("splitGoals", false),
    cacheDir: cacheDir === "" ? "" : path.resolve(folderOf(document), cacheDir),
    timeoutSecs: config.get<number>("timeoutSecs", 300),
    cargo: config.get<string[]>("cargoCommand", ["cargo"]),
  };
}

/// What one crate, or the one file, of a run left, ready to show.
interface Unit extends report.Judged {
  /// The Testing view's item of the crate or the file.
  id: string;
  /// The file the unit's item and findings without a place are at.
  file: string;
  report: format.Report;
  diagnostics: report.RustcDiagnostic[];
  /// The directories the report's files and rustc's are relative to.
  root: string;
  cwd: string;
}

/// What a run left: its crates or its file, and its own outcome when it did not end with success.
interface Run {
  units: Unit[];
  failure: report.Outcome | undefined;
}

/// A run of one function only: its lines, and the path `THRUST_VERIFY_ONLY` names it by.
interface Scope {
  file: string;
  fn: items.FnItem;
  selection: string;
}

/// Where a document is verified: as a file of its own, or as a file of a cargo target.
type Place = { kind: "file"; file: string } | { kind: "cargo"; metadata: cargo.Metadata; target: cargo.Target };

/// The key of a place's runs: a run replaces the results of the last run of the same key.
function keyOf(place: Place): string {
  return place.kind === "cargo" ? place.metadata.workspaceRoot : place.file;
}

/// What the status bar calls a place's run: the file, or the workspace's directory.
function nameOf(place: Place): string {
  return path.basename(keyOf(place));
}

const UNSAVED = "save the file first: Thrust checks it as saved";

class Thrust implements vscode.InlayHintsProvider, vscode.HoverProvider, vscode.CodeLensProvider, vscode.Disposable {
  readonly output = vscode.window.createOutputChannel("Thrust");
  private readonly diagnostics = vscode.languages.createDiagnosticCollection("thrust");
  private readonly status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 10);
  private readonly hintsChanged = new vscode.EventEmitter<void>();
  readonly onDidChangeInlayHints = this.hintsChanged.event;
  private readonly tests = vscode.tests.createTestController("thrust", "Thrust");
  /// By file path: the hints of the last run, for the inlay hints and the hovers.
  private readonly shown = new Map<string, report.Hint[]>();
  /// By run key: the files its runs put diagnostics or hints in, which its next full run clears.
  private readonly published = new Map<string, Set<string>>();
  /// The key of the run the status bar shows.
  private statusKey: string | undefined;
  /// The run in progress, by run key.
  private readonly running = new Map<string, AbortController>();
  /// The Testing view's items of crates and files, with their run's key; the others are
  /// functions'.
  private readonly unitKeys = new WeakMap<vscode.TestItem, string>();

  constructor(private readonly wrapper: string) {
    this.status.command = "thrust.showOutput";
    this.status.text = "$(shield) Thrust";
    this.status.tooltip = "Thrust: not run yet";
    this.status.show();
    this.tests.createRunProfile("Verify", vscode.TestRunProfileKind.Run, (request, token) => this.runTests(request, token), true);
  }

  dispose(): void {
    for (const controller of this.running.values()) {
      controller.abort();
    }
    this.output.dispose();
    this.diagnostics.dispose();
    this.status.dispose();
    this.hintsChanged.dispose();
    this.tests.dispose();
  }

  /// Verifies the document, or only the function `fn` of it, and shows the result; `testRun`
  /// takes the functions' statuses, and `token` stops the run, when the Testing view started it.
  /// The items the run decides are invalidated at its start. It does not run while a Rust file
  /// of its crate or workspace has unsaved changes, since Thrust checks the files as saved, and
  /// discards its result when one changed meanwhile; it returns why it did not show a result.
  async verify(document: vscode.TextDocument, fn?: items.FnItem, testRun?: vscode.TestRun, token?: vscode.CancellationToken): Promise<string | undefined> {
    let config: cargo.CargoConfig;
    let place: Place;
    try {
      config = runConfig(document);
      place = await placeOf(document, config);
    } catch (err) {
      this.showStatus(undefined, path.basename(document.uri.fsPath), { verdict: "error", detail: messageOf(err) });
      return messageOf(err);
    }
    const domain = domainOf(place);
    const dirty = rustDocuments(domain).find((d) => d.isDirty);
    if (dirty) {
      const why = `${path.basename(dirty.uri.fsPath)} has unsaved changes; ${UNSAVED}`;
      vscode.window.showWarningMessage(`Thrust: ${why}.`);
      return why;
    }
    const versions = new Map(rustDocuments(domain).map((d) => [d.uri.fsPath, d.version]));
    const key = keyOf(place);
    this.running.get(key)?.abort();
    const controller = new AbortController();
    this.running.set(key, controller);
    const cancelling = token?.onCancellationRequested(() => controller.abort());
    let name = nameOf(place);
    // Without a result to show: why, in the status bar unless a newer run has it.
    const without = (outcome: report.Outcome): string => {
      if (this.running.get(key) === controller) {
        this.showStatus(key, name, outcome);
      }
      return outcome.detail;
    };
    try {
      const scope = fn ? scopeOf(document, place, fn) : undefined;
      name = scope?.selection ?? name;
      this.invalidate(key, scope);
      this.statusKey = key;
      this.status.text = `$(sync~spin) Thrust: verifying ${name}`;
      this.status.tooltip = document.uri.fsPath;
      const result =
        place.kind === "cargo"
          ? await this.runCargo(place, config, scope, controller.signal)
          : await this.runFile(place.file, config, scope, controller.signal);
      if (!result) {
        return without({ verdict: "unknown", detail: "stopped" });
      }
      // A document opened during the run counts only when it has unsaved changes.
      const changed = rustDocuments(domain).find((d) =>
        versions.has(d.uri.fsPath) ? versions.get(d.uri.fsPath) !== d.version : d.isDirty,
      );
      if (changed) {
        return without({ verdict: "unknown", detail: `${path.basename(changed.uri.fsPath)} changed during the run; its result is not shown` });
      }
      this.show(key, name, result, scope, testRun);
      return undefined;
    } catch (err) {
      return without({ verdict: "error", detail: messageOf(err) });
    } finally {
      cancelling?.dispose();
      if (this.running.get(key) === controller) {
        this.running.delete(key);
      }
    }
  }

  /// Marks the results of the items a run of `key` decides as outdated: the whole key's, or the
  /// items on the lines of the scope's function.
  private invalidate(key: string, scope: Scope | undefined): void {
    const outdated: vscode.TestItem[] = [];
    this.tests.items.forEach((root) => {
      if (this.unitKeys.get(root) !== key) {
        return;
      }
      if (!scope) {
        outdated.push(root);
        return;
      }
      root.children.forEach((child) => {
        if (onLines(child, scope)) {
          outdated.push(child);
        }
      });
    });
    if (outdated.length > 0) {
      this.tests.invalidateTestResults(outdated);
    }
  }

  /// Marks the results a saved file makes outdated, in the Testing view, on the diagnostics and
  /// hints, and in the status bar unless a run is in progress: those of every crate of a cargo
  /// workspace holding it (a crate may use another), and of a file run on its own whose directory
  /// holds it (a module of it).
  invalidateFile(file: string): void {
    const outdates = (key: string | undefined) =>
      key !== undefined && (key === file || isInside(file, key.endsWith(".rs") ? path.dirname(key) : key));
    const outdated: vscode.TestItem[] = [];
    this.tests.items.forEach((root) => {
      if (outdates(this.unitKeys.get(root))) {
        outdated.push(root);
      }
    });
    if (outdated.length > 0) {
      this.tests.invalidateTestResults(outdated);
    }
    for (const [key, files] of this.published) {
      if (outdates(key)) {
        files.forEach((f) => this.markOutdated(f));
      }
    }
    this.hintsChanged.fire();
    if (outdates(this.statusKey) && !this.running.has(this.statusKey ?? "") && !this.status.text.startsWith(OUTDATED_ICON)) {
      this.status.text = `${OUTDATED_ICON} ${this.status.text.replace(/^\$\([^)]*\) /, "")} (outdated)`;
      this.status.tooltip = `${path.basename(file)} was saved after this run.\n${this.status.tooltip}`;
    }
  }

  /// Marks the diagnostics and hints shown in `file` as of a run before the last save.
  private markOutdated(file: string): void {
    const uri = vscode.Uri.file(file);
    this.diagnostics.set(uri, (this.diagnostics.get(uri) ?? []).map(outdatedDiagnostic));
    this.shown.set(file, (this.shown.get(file) ?? []).map(outdatedHint));
  }

  private async runFile(file: string, config: RunConfig, scope: Scope | undefined, signal: AbortSignal): Promise<Run | undefined> {
    const result = await run(file, config, signal, scope?.selection);
    if (result.cancelled) {
      return undefined;
    }
    const inv = result.invocation;
    this.log(inv, result);
    const parsed = format.parseReport(result.report);
    const { diagnostics, other } = report.parseDiagnostics(result.stderr);
    const failure = report.failureOf(result.exitCode, result.signal, other);
    const outcome = result.timedOut ? stopped() : report.verdictOf(failure, parsed, diagnostics);
    const root = report.reportRoot(parsed, inv.cwd);
    const functions = report.functionResults(parsed);
    const unit: Unit = { id: file, label: path.basename(file), file, checked: true, report: parsed, diagnostics, outcome, functions, root, cwd: inv.cwd };
    return { units: [unit], failure: failure === undefined ? undefined : { verdict: "error", detail: failure } };
  }

  /// The crates of a check: for the workspace, every lib and bin target it was to check, those
  /// cargo did not reach unchecked; for one function, its target; and the other crates that
  /// failed on the way (a build script, a dependency).
  private async runCargo(
    place: { metadata: cargo.Metadata; target: cargo.Target },
    config: cargo.CargoConfig,
    scope: Scope | undefined,
    signal: AbortSignal,
  ): Promise<Run | undefined> {
    const only = scope ? { target: place.target, selection: scope.selection } : undefined;
    const result = await cargo.runCargo(place.metadata, config, this.wrapper, only, signal);
    if (result.cancelled) {
      return undefined;
    }
    this.log(result.invocation, result);
    const cwd = place.metadata.workspaceRoot;
    const unitOf = (target: cargo.Target, crate: cargo.CrateRun | undefined): Unit => {
      const parsed = format.parseReport(crate?.report ?? "");
      // Of a run stopped at the time limit, a crate checked before keeps its result.
      const cut = result.timedOut && (!crate || (crate.failure !== undefined && !parsed.verdict));
      const outcome = cut ? stopped() : crate ? cargo.crateOutcome(crate, parsed) : unreached();
      const id = `${cwd}#${target.package}/${target.kind}/${target.name}`;
      const label = `${target.package} (${target.kind === "bin" ? `bin ${target.name}` : target.kind})`;
      const diagnostics = crate?.diagnostics ?? [];
      const functions = report.functionResults(parsed);
      const root = report.reportRoot(parsed, cwd);
      return { id, label, file: target.srcPath, checked: crate !== undefined, report: parsed, diagnostics, outcome, functions, root, cwd };
    };
    const key = cargo.targetKey;
    const failedElsewhere = (selected: cargo.Target[]) =>
      result.crates.filter((c) => c.failure !== undefined && !selected.some((t) => key(t) === key(c.target)));
    const asked = only ? [only.target] : cargo.askedTargets(place.metadata, result.crates);
    const units = asked.map((t) => unitOf(t, result.crates.find((c) => key(c.target) === key(t))));
    const failed = report.failureOf(result.exitCode, result.signal, result.stderr.split("\n").filter((l) => l.trim() !== ""));
    const failure = result.timedOut ? stopped() : failed === undefined ? undefined : ({ verdict: "error", detail: `cargo failed, ${failed}` } as const);
    return { units: [...units, ...failedElsewhere(asked).map((c) => unitOf(c.target, c))], failure };
  }

  private log(
    command: { cwd: string; env: Record<string, string>; program: string; args: string[] },
    result: { exitCode: number | null; signal: string | null; timedOut: boolean; durationMs: number; stderr: string },
  ): void {
    const vars = Object.entries(command.env)
      .map(([k, v]) => `${k}=${JSON.stringify(v)}`)
      .join(" ");
    this.output.appendLine(`$ cd ${command.cwd} && ${vars} ${command.program} ${command.args.join(" ")}`);
    const ended = report.statusText(result.exitCode, result.signal);
    this.output.appendLine(`${ended}${result.timedOut ? " (stopped at the time limit)" : ""}, ${result.durationMs} ms`);
    if (result.stderr.trim() !== "") {
      this.output.appendLine(result.stderr.trimEnd());
    }
  }

  /// Shows a run's result. Its verdict is `report.runOutcome`'s, and for a run of one function
  /// that function's. A crate the run did not reach tells so where its earlier findings go.
  private show(key: string, name: string, { units, failure }: Run, scope: Scope | undefined, testRun: vscode.TestRun | undefined): void {
    const findings = units.filter((u) => u.checked || (!scope && this.hasFindings(key, u))).flatMap(unitFindings);
    const hints = units.flatMap((u) => report.hints(u.report).map((h) => ({ ...h, location: report.resolveLocation(h.location, u.root) })));
    if (scope) {
      this.publishScoped(key, findings, hints, scope, readable(units[0]) ? path.dirname(units[0].file) : undefined);
    } else {
      this.publish(key, findings, hints);
    }
    const scoped = this.showTests(key, units, scope, testRun);
    const outcome = report.runOutcome(units, failure);
    if (scoped) {
      this.showStatus(key, name, functionOutcome(scoped, outcome));
    } else {
      this.showStatus(key, name, outcome, report.notChecked(units.flatMap((u) => u.functions)));
    }
  }

  /// Whether the key's last runs left diagnostics in the unit's files.
  private hasFindings(key: string, unit: Unit): boolean {
    const files = [...(this.published.get(key) ?? [])].filter((file) => isInside(file, path.dirname(unit.file)));
    return files.some((file) => (this.diagnostics.get(vscode.Uri.file(file)) ?? []).length > 0);
  }

  /// Replaces the diagnostics and hints of the key's last runs with the run's.
  private publish(key: string, findings: report.Finding[], hints: report.Hint[]): void {
    for (const file of this.published.get(key) ?? []) {
      this.diagnostics.delete(vscode.Uri.file(file));
      this.shown.delete(file);
    }
    const files = new Set<string>();
    const lines = new Lines();
    for (const [file, list] of byFile(findings)) {
      this.diagnostics.set(vscode.Uri.file(file), list.map((f) => toDiagnostic(f, lines)));
      files.add(file);
    }
    for (const hint of hints) {
      this.shown.set(hint.location.file, [...(this.shown.get(hint.location.file) ?? []), hint]);
      files.add(hint.location.file);
    }
    this.published.set(key, files);
    this.hintsChanged.fire();
  }

  /// A run of one function: when its report can be read, its findings and hints on the
  /// function's lines replace those there, and rustc's diagnostics in the files of its crate
  /// (under `crateDir`) are replaced by its own, as the crate compiled; when it cannot be read (a
  /// compile error, an entry selecting nothing), all of its findings are added to what is shown.
  private publishScoped(key: string, findings: report.Finding[], hints: report.Hint[], scope: Scope, crateDir: string | undefined): void {
    const replaces = crateDir !== undefined;
    const inScope = (location: report.Location) =>
      location.file === scope.file && location.line >= scope.fn.line && location.line <= scope.fn.endLine;
    const added = findings.filter((f) => !replaces || inScope(f.location) || f.source === "rustc");
    const files = this.published.get(key) ?? new Set<string>();
    for (const file of crateDir === undefined ? [] : [...files].filter((f) => isInside(f, crateDir))) {
      const uri = vscode.Uri.file(file);
      this.diagnostics.set(uri, (this.diagnostics.get(uri) ?? []).filter((d) => !d.source?.startsWith("rustc")));
    }
    const lines = new Lines();
    const grouped = byFile(added);
    if (replaces && !grouped.has(scope.file)) {
      grouped.set(scope.file, []);
    }
    for (const [file, list] of grouped) {
      const uri = vscode.Uri.file(file);
      const old = (this.diagnostics.get(uri) ?? []).filter(
        (d) => !(replaces && inScope({ file, line: d.range.start.line + 1, column: 1 })),
      );
      const fresh = list.map((f) => toDiagnostic(f, lines));
      this.diagnostics.set(uri, [...old.filter((o) => !fresh.some((d) => sameDiagnostic(o, d))), ...fresh]);
      files.add(file);
    }
    if (replaces) {
      this.shown.set(scope.file, (this.shown.get(scope.file) ?? []).filter((h) => !inScope(h.location)));
      for (const hint of hints.filter((h) => inScope(h.location))) {
        this.shown.set(hint.location.file, [...(this.shown.get(hint.location.file) ?? []), hint]);
      }
    }
    this.published.set(key, files);
    this.hintsChanged.fire();
  }

  /// The status bar: the verdict of `what`, with a `note` on it, and the detail on hover.
  private showStatus(key: string | undefined, what: string, outcome: report.Outcome, note = ""): void {
    const icon = { safe: "$(pass)", unsafe: "$(error)", unknown: "$(question)", error: "$(warning)" }[outcome.verdict];
    this.statusKey = key;
    this.status.text = `${icon} Thrust: ${outcome.verdict}${note === "" ? "" : `, ${note}`} · ${what}`;
    this.status.tooltip = `${what}: ${outcome.detail}\nClick for the output of the run.`;
  }

  /// The Testing view: an item per crate or file with its verdict, and under it an item per
  /// function the report names with its status. A crate the run did not reach is skipped with its
  /// functions. A run of one function updates that function's item, and the items of crates
  /// that failed on the way.
  private showTests(
    key: string,
    units: Unit[],
    scope: Scope | undefined,
    testRun: vscode.TestRun | undefined,
  ): report.FunctionResult | undefined {
    const target = testRun ?? this.tests.createTestRun(new vscode.TestRunRequest(), "Thrust", false);
    try {
      return this.showUnits(key, units, scope, target);
    } finally {
      if (!testRun) {
        target.end();
      }
    }
  }

  private showUnits(key: string, units: Unit[], scope: Scope | undefined, target: vscode.TestRun): report.FunctionResult | undefined {
    let scoped: report.FunctionResult | undefined;
    for (const unit of units) {
      const unitItem = this.unitItem(key, unit);
      if (scope && unit === units[0]) {
        scoped = this.showScoped(unit, unitItem, scope, target);
      } else if (!unit.checked) {
        setState(target, unitItem, "not_checked", [new vscode.TestMessage(unit.outcome.detail)]);
        unitItem.children.forEach((child) => target.skipped(child));
      } else if (scope) {
        setState(target, unitItem, "unknown", [new vscode.TestMessage(unit.outcome.detail)]);
      } else {
        this.showUnit(unit, unitItem, target);
      }
    }
    return scoped;
  }

  private showUnit(unit: Unit, unitItem: vscode.TestItem, testRun: vscode.TestRun): void {
    const ids = itemIds(unit, unit.functions);
    const items = unit.functions.map((r, k) => this.fnItem(unit, r, ids[k]));
    unitItem.children.replace(items);
    unit.functions.forEach((result, k) => setState(testRun, items[k], result.status, resultMessages(result, unit)));
    const status = unitStatus(unit);
    const why = status === "not_checked" ? "no function was verified" : unit.outcome.detail;
    setState(testRun, unitItem, status, [new vscode.TestMessage(why)]);
  }

  /// The function's item: the one of the report's function line for it, by its id (created if
  /// missing, its range moved to the line's span); without such a line (the function not
  /// compiled, no report to read), found by its lines and name, errored with why.
  private showScoped(unit: Unit, unitItem: vscode.TestItem, scope: Scope, testRun: vscode.TestRun): report.FunctionResult {
    const file = path.relative(unit.root, scope.file);
    const found = report.statusWithin(unit.report, file, scope.fn);
    // The report's own line for the function, or one in its name when the result is another's
    // on its lines (a refutation in a nested function, nothing said).
    const own = found?.span?.line === scope.fn.fnLine && report.lastSegment(found.fn) === scope.fn.name ? found : undefined;
    const result: report.FunctionResult = own ?? {
      fn: scope.selection,
      span: spanOf(file, scope.fn),
      failures: found?.failures ?? [],
      status: found?.status ?? "unknown",
      message: found?.message ?? unit.outcome.detail,
    };
    const item = own ? this.ownItem(unit, unitItem, own) : (itemOf(unitItem, scope) ?? this.fnItem(unit, result, `${unit.id}::${result.fn}`));
    unitItem.children.add(item);
    setState(testRun, item, result.status, resultMessages(result, unit));
    return result;
  }

  private unitItem(key: string, unit: Unit): vscode.TestItem {
    const existing = this.tests.items.get(unit.id);
    if (existing) {
      return existing;
    }
    const item = this.tests.createTestItem(unit.id, unit.label, vscode.Uri.file(unit.file));
    this.unitKeys.set(item, key);
    this.tests.items.add(item);
    return item;
  }

  /// The item of a function line of the report, by the id the unit's results give it.
  private ownItem(unit: Unit, unitItem: vscode.TestItem, own: report.FunctionResult): vscode.TestItem {
    const results = unit.functions;
    const k = results.findIndex((r) => r.fn === own.fn && r.span?.file === own.span?.file && r.span?.line === own.span?.line);
    const id = itemIds(unit, results)[k] ?? `${unit.id}::${own.fn}`;
    const item = unitItem.children.get(id) ?? this.fnItem(unit, own, id);
    setRange(item, own.span);
    return item;
  }

  private fnItem(unit: Unit, result: report.FunctionResult, id: string): vscode.TestItem {
    const file = result.span ? path.resolve(unit.root, result.span.file) : unit.file;
    const item = this.tests.createTestItem(id, result.fn, vscode.Uri.file(file));
    setRange(item, result.span);
    return item;
  }

  /// A run from the Testing view: a function's item runs that function, a crate's or a file's
  /// item (or all of them) the whole of it, once per cargo workspace or file; a function under a
  /// requested crate or file is covered by that run.
  private async runTests(request: vscode.TestRunRequest, token: vscode.CancellationToken): Promise<void> {
    const testRun = this.tests.createTestRun(request, "Thrust", false);
    const requested: vscode.TestItem[] = [];
    if (request.include) {
      requested.push(...request.include);
    } else {
      this.tests.items.forEach((item) => requested.push(item));
    }
    const excluded = new Set(request.exclude ?? []);
    requested.splice(0, requested.length, ...requested.filter((item) => !excluded.has(item)));
    const wholeKeys = new Set(requested.flatMap((item) => this.unitKeys.get(item) ?? []));
    const done = new Set<string>();
    for (const item of requested) {
      testRun.started(item);
    }
    try {
      for (const item of requested) {
        if (token.isCancellationRequested) {
          break;
        }
        const key = this.unitKeys.get(item);
        const parentKey = item.parent ? this.unitKeys.get(item.parent) : undefined;
        const covered = key !== undefined ? done.has(key) : parentKey !== undefined && wholeKeys.has(parentKey);
        if (covered) {
          continue;
        }
        if (key !== undefined) {
          done.add(key);
        }
        await this.runItem(item, key === undefined, testRun, token);
      }
    } finally {
      testRun.end();
    }
  }

  /// Runs an item: a function's by the function of the file at its line, as the code lens does.
  private async runItem(item: vscode.TestItem, isFunction: boolean, testRun: vscode.TestRun, token: vscode.CancellationToken): Promise<void> {
    if (!item.uri) {
      return;
    }
    let document: vscode.TextDocument;
    try {
      document = await vscode.workspace.openTextDocument(item.uri);
    } catch (err) {
      testRun.errored(item, new vscode.TestMessage(messageOf(err)));
      return;
    }
    const line = (item.range?.start.line ?? 0) + 1;
    const fn = isFunction ? items.functionsIn(document.getText()).find((f) => f.line <= line && line <= f.endLine) : undefined;
    if (isFunction && !fn) {
      testRun.errored(item, new vscode.TestMessage("no function with a body at this line of the file"));
      return;
    }
    if (fn && report.lastSegment(item.label) !== fn.name) {
      testRun.errored(item, new vscode.TestMessage(`defined inside \`${fn.name}\`: run that function`));
      return;
    }
    const refused = await this.verify(document, fn, testRun, token);
    if (refused) {
      testRun.errored(item, new vscode.TestMessage(refused));
    }
  }

  provideCodeLenses(document: vscode.TextDocument): vscode.CodeLens[] {
    if (!settings(document).get<boolean>("codeLens", true)) {
      return [];
    }
    return items.functionsIn(document.getText()).map(
      (fn) =>
        new vscode.CodeLens(new vscode.Range(fn.line - 1, 0, fn.line - 1, 0), {
          title: "Verify this function",
          tooltip: `Thrust with THRUST_VERIFY_ONLY on ${fn.path.join("::")}`,
          command: "thrust.verifyFunction",
          arguments: [document.uri.toString(), fn],
        }),
    );
  }

  provideInlayHints(document: vscode.TextDocument, range: vscode.Range): vscode.InlayHint[] {
    if (!settings(document).get<boolean>("inlayHints", true)) {
      return [];
    }
    const hints = this.shown.get(document.uri.fsPath) ?? [];
    return hints
      .filter((h) => h.location.line - 1 >= range.start.line && h.location.line - 1 <= range.end.line)
      .filter((h) => h.location.line - 1 < document.lineCount)
      .map((h) => {
        const end = document.lineAt(h.location.line - 1).range.end;
        const hint = new vscode.InlayHint(end, h.label);
        hint.paddingLeft = true;
        hint.tooltip = new vscode.MarkdownString().appendCodeblock(h.tooltip, "text");
        return hint;
      });
  }

  provideHover(document: vscode.TextDocument, position: vscode.Position): vscode.Hover | undefined {
    const hints = this.shown.get(document.uri.fsPath) ?? [];
    const onLine = hints.filter((h) => h.location.line - 1 === position.line);
    if (onLine.length === 0) {
      return undefined;
    }
    const markdown = new vscode.MarkdownString();
    for (const hint of onLine) {
      markdown.appendCodeblock(hint.tooltip, "text");
    }
    return new vscode.Hover(markdown);
  }
}

/// A file of a cargo target when the workspace folder has a Cargo.toml and a target of the
/// workspace holds the file; otherwise the file on its own.
async function placeOf(document: vscode.TextDocument, config: cargo.CargoConfig): Promise<Place> {
  const file = document.uri.fsPath;
  const folder = folderOf(document);
  if (!fs.existsSync(path.join(folder, "Cargo.toml"))) {
    return { kind: "file", file };
  }
  const metadata = await cargo.metadataOf(folder, config.cargo);
  const target = cargo.targetOf(file, metadata);
  return target ? { kind: "cargo", metadata, target } : { kind: "file", file };
}

/// The function `fn` of the document, named for `THRUST_VERIFY_ONLY` by its module in the crate:
/// the file's place under the cargo target's root, or the crate root for a file on its own.
function scopeOf(document: vscode.TextDocument, place: Place, fn: items.FnItem): Scope {
  const file = document.uri.fsPath;
  const modulePath = place.kind === "cargo" ? (items.modulePathOf(file, place.target.srcPath) ?? []) : [];
  return { file, fn, selection: items.selectionPath(modulePath, fn) };
}

/// The outcome of a function's run in the status bar: its status's, or the run's when that is an
/// error the function does not tell (no report to read, a run that failed).
function functionOutcome(fn: report.FunctionResult, run: report.Outcome): report.Outcome {
  if (fn.status === "fail") {
    return { verdict: "unsafe", detail: fn.message };
  }
  if (run.verdict === "error") {
    return run;
  }
  return { verdict: fn.status === "pass" ? "safe" : "unknown", detail: fn.message };
}

/// The directory whose Rust files a run of the place reads: the workspace's, or the file's.
function domainOf(place: Place): string {
  return place.kind === "cargo" ? place.metadata.workspaceRoot : path.dirname(place.file);
}

function rustDocuments(dir: string): readonly vscode.TextDocument[] {
  return vscode.workspace.textDocuments.filter(
    (d) => d.uri.scheme === "file" && d.languageId === "rust" && isInside(d.uri.fsPath, dir),
  );
}

function isInside(file: string, dir: string): boolean {
  const relative = path.relative(dir, file);
  return relative !== "" && !relative.startsWith("..") && !path.isAbsolute(relative);
}

/// Whether the unit's report can be read: it has a verdict, of a version this extension reads.
function readable(unit: Unit): boolean {
  return unit.report.verdict !== undefined && format.refusal(unit.report) === undefined;
}

/// The child of `unitItem` whose range starts on the lines of the scope's function.
function onLines(item: vscode.TestItem, scope: Scope): boolean {
  const line = item.range ? item.range.start.line + 1 : 0;
  return item.uri?.fsPath === scope.file && line >= scope.fn.line && line <= scope.fn.endLine;
}

/// The function's item among the children starting on its lines, which may be its closures' or
/// its nested functions': the one of its name (`<Pair as Scale>::scale` for `scale`); none when
/// none is.
function itemOf(unitItem: vscode.TestItem, scope: Scope): vscode.TestItem | undefined {
  let found: vscode.TestItem | undefined;
  unitItem.children.forEach((child) => {
    if (!found && onLines(child, scope) && report.lastSegment(child.label) === scope.fn.name) {
      found = child;
    }
  });
  return found;
}

function byFile(findings: report.Finding[]): Map<string, report.Finding[]> {
  const grouped = new Map<string, report.Finding[]>();
  for (const finding of findings) {
    grouped.set(finding.location.file, [...(grouped.get(finding.location.file) ?? []), finding]);
  }
  return grouped;
}

const OUTDATED_ICON = "$(history)";
const OUTDATED = "outdated: ";

/// The diagnostic marked, once, as of a run before the last save.
function outdatedDiagnostic(d: vscode.Diagnostic): vscode.Diagnostic {
  const marked = new vscode.Diagnostic(d.range, d.message, d.severity);
  marked.relatedInformation = d.relatedInformation;
  marked.source = d.source?.endsWith("(outdated)") ? d.source : `${d.source} (outdated)`;
  return marked;
}

function outdatedHint(hint: report.Hint): report.Hint {
  return hint.label.startsWith(OUTDATED) ? hint : { ...hint, label: `${OUTDATED}${hint.label}`, tooltip: `${OUTDATED}${hint.tooltip}` };
}

function sameDiagnostic(a: vscode.Diagnostic, b: vscode.Diagnostic): boolean {
  return a.message === b.message && a.range.start.line === b.range.start.line && a.range.start.character === b.range.start.character;
}

function stopped(): report.Outcome {
  return { verdict: "unknown", detail: "stopped at thrust.timeoutSecs" };
}

function unreached(): report.Outcome {
  return { verdict: "unknown", detail: "no result: cargo did not reach this crate (a crate it depends on failed?)" };
}

function messageOf(err: unknown): string {
  return err instanceof Error ? err.message : String(err);
}

function spanOf(file: string, fn: items.FnItem): format.Range {
  return { file, line: fn.line, column: 1, end_line: fn.endLine, end_column: 1 };
}

/// The ids of the items of the unit's functions: by name, the second and later of one name (two
/// `_::helper` in two `const _` blocks) numbered after it, so that an id stays as the code moves.
function itemIds(unit: Unit, results: report.FunctionResult[]): string[] {
  const seen = new Map<string, number>();
  return results.map((r) => {
    const n = (seen.get(r.fn) ?? 0) + 1;
    seen.set(r.fn, n);
    return n === 1 ? `${unit.id}::${r.fn}` : `${unit.id}::${r.fn}#${n}`;
  });
}

function setRange(item: vscode.TestItem, span: format.Range | null): void {
  if (span) {
    item.range = new vscode.Range(span.line - 1, 0, span.end_line - 1, 0);
  }
}

/// The findings of a unit with their files resolved; one outside the user's files (the injected
/// std.rs) goes to the start of the unit's file.
function unitFindings(unit: Unit): report.Finding[] {
  const fallback = { file: unit.file, line: 1, column: 1 };
  return report
    .findings(unit.report, unit.diagnostics, unit.outcome, fallback)
    .map((f) => report.resolveFinding(f, unit.root, unit.cwd))
    .map((f) => (fs.existsSync(f.location.file) ? f : atStart(f, unit.file)));
}

/// The status of a crate's or a file's item: its verdict's, but one no function of which was
/// verified is not checked rather than passing.
function unitStatus(unit: Unit): report.Status {
  if (unit.outcome.verdict === "safe") {
    return report.verifies(unit.functions) ? "pass" : "not_checked";
  }
  return unit.outcome.verdict === "unsafe" ? "fail" : "unknown";
}

/// A passing function passes, a failing one fails, one whose body was not checked is skipped with
/// the reason as its description, and one the run decides neither way is errored: the run could
/// not give it a verdict.
function setState(testRun: vscode.TestRun, item: vscode.TestItem, status: report.Status, messages: vscode.TestMessage[]): void {
  item.description = status === "not_checked" ? messages.map((m) => String(m.message)).join("; ") : undefined;
  if (status === "pass") {
    testRun.passed(item);
  } else if (status === "fail") {
    testRun.failed(item, messages);
  } else if (status === "not_checked") {
    testRun.skipped(item);
  } else {
    testRun.errored(item, messages);
  }
}

/// A message per refutation at its span, or the result's message.
function resultMessages(result: report.FunctionResult, unit: Unit): vscode.TestMessage[] {
  const lines = new Lines();
  const located = result.failures.flatMap((failure) => {
    const location = report.locationOf(failure.span);
    if (!location) {
      return [];
    }
    const resolved = report.resolveLocation(location, unit.root);
    const message = new vscode.TestMessage(report.failureLine(failure));
    message.location = new vscode.Location(vscode.Uri.file(resolved.file), toRange(resolved, lines));
    return [message];
  });
  return located.length > 0 ? located : [new vscode.TestMessage(result.message)];
}

function atStart(finding: report.Finding, file: string): report.Finding {
  const { file: original, line, column } = finding.location;
  return {
    ...finding,
    location: { file, line: 1, column: 1 },
    message: `${finding.message}\n(at ${path.basename(original)}:${line}:${column})`,
  };
}

/// The lines of the files the findings point into, read once per run.
class Lines {
  private readonly files = new Map<string, string[]>();

  /// The text of the 0-based `line` of `file`, empty when there is none.
  text(file: string, line: number): string {
    let lines = this.files.get(file);
    if (!lines) {
      lines = readLines(file);
      this.files.set(file, lines);
    }
    return lines[line] ?? "";
  }
}

function readLines(file: string): string[] {
  try {
    return fs.readFileSync(file, "utf8").split("\n");
  } catch {
    return [];
  }
}

/// The editor's range of a location, its columns turned from characters into UTF-16 units.
function toRange(location: report.Location, lines: Lines): vscode.Range {
  const line = Math.max(location.line - 1, 0);
  const text = lines.text(location.file, line);
  const start = report.utf16Column(text, location.column) - 1;
  if (location.endLine !== undefined && location.endColumn !== undefined) {
    const endLine = Math.max(location.endLine - 1, 0);
    const end = report.utf16Column(lines.text(location.file, endLine), location.endColumn) - 1;
    return new vscode.Range(line, start, endLine, end);
  }
  // A start only (a function's or a loop's start, a zero-width span):
  // the range runs to the end of the line, or covers the line when the start is at its end.
  return new vscode.Range(line, start < text.length ? start : 0, line, text.length);
}

function toDiagnostic(finding: report.Finding, lines: Lines): vscode.Diagnostic {
  const severity = {
    error: vscode.DiagnosticSeverity.Error,
    warning: vscode.DiagnosticSeverity.Warning,
    information: vscode.DiagnosticSeverity.Information,
  }[finding.severity];
  const diagnostic = new vscode.Diagnostic(toRange(finding.location, lines), finding.message, severity);
  diagnostic.source = finding.source;
  diagnostic.relatedInformation = finding.related.map(
    (r) =>
      new vscode.DiagnosticRelatedInformation(
        new vscode.Location(vscode.Uri.file(r.location.file), toRange(r.location, lines)),
        r.message,
      ),
  );
  return diagnostic;
}
