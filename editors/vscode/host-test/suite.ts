// What the extension shows in a real VS Code after a run of a file: the diagnostics, the inlay
// hints and the code lenses the editor gets, which the unit tests see through a stub of its API.

import * as assert from "assert";
import * as path from "path";
import * as vscode from "vscode";

const here = path.join(__dirname, "..", "..");

/// The command of a run: the real Thrust, or the captured run of the fixture `name`.
function command(name: string): string[] {
  const thrust = process.env.THRUST_RUSTC;
  return thrust
    ? ["rustup", "run", "nightly-2025-09-08", thrust]
    : [process.env.NODE ?? "node", path.join(here, "test", "fake-thrust.js"), path.join(here, "test", "fixtures", name)];
}

async function open(name: string): Promise<vscode.TextDocument> {
  const folder = vscode.workspace.workspaceFolders?.[0];
  assert.ok(folder, "the fixtures are the workspace folder");
  await vscode.workspace.getConfiguration("thrust").update("command", command(name), vscode.ConfigurationTarget.Workspace);
  const document = await vscode.workspace.openTextDocument(vscode.Uri.joinPath(folder.uri, `${name}.rs`));
  await vscode.window.showTextDocument(document);
  return document;
}

/// The inlay hints of the whole document, `line: label`.
async function hints(document: vscode.TextDocument): Promise<string[]> {
  const whole = new vscode.Range(0, 0, document.lineCount, 0);
  const found = await vscode.commands.executeCommand<vscode.InlayHint[]>("vscode.executeInlayHintProvider", document.uri, whole);
  return found.map((h) => `${h.position.line + 1}: ${typeof h.label === "string" ? h.label : h.label.map((p) => p.value).join("")}`);
}

const cases: [string, () => Promise<void>][] = [
  [
    "a refuted obligation is an error at its clause, with the values it fails at",
    async () => {
      const document = await open("unsafe");
      await vscode.commands.executeCommand("thrust.verifyFile");
      const errors = vscode.languages.getDiagnostics(document.uri).filter((d) => d.severity === vscode.DiagnosticSeverity.Error);
      assert.strictEqual(errors.length, 1, JSON.stringify(errors));
      assert.match(errors[0].message, /^refuted: ensures in `withdraw`\nwhere it fails: /);
      assert.strictEqual(errors[0].range.start.line, 2);
      assert.strictEqual(document.getText(errors[0].range), "fn withdraw(b: i64, a: i64) -> i64");
      const annotation = errors[0].relatedInformation?.find((r) => r.message === "the annotation it checks");
      assert.ok(annotation, "the annotation is related information");
      assert.strictEqual(document.getText(annotation.location.range), "result == b - a");
    },
  ],
  [
    "an inferred invariant is an inlay hint at its loop, and the file has no error",
    async () => {
      const document = await open("safe");
      await vscode.commands.executeCommand("thrust.verifyFile");
      assert.deepStrictEqual(vscode.languages.getDiagnostics(document.uri), []);
      const shown = await hints(document);
      assert.ok(shown.some((h) => h.includes("inferred invariant: ")), shown.join("\n"));
    },
  ],
  [
    "each function has a code lens that verifies it",
    async () => {
      const document = await open("unsafe");
      const lenses = await vscode.commands.executeCommand<vscode.CodeLens[]>("vscode.executeCodeLensProvider", document.uri);
      const lines = lenses.filter((l) => l.command?.command === "thrust.verifyFunction").map((l) => l.range.start.line + 1);
      assert.deepStrictEqual(lines, [1, 7, 19]);
    },
  ],
];

/// Called by VS Code in its extension host; a rejection fails the run.
export async function run(): Promise<void> {
  const failed: string[] = [];
  for (const [name, check] of cases) {
    try {
      await check();
      console.log(`ok - ${name}`);
    } catch (error) {
      console.log(`not ok - ${name}\n${error instanceof Error ? error.stack : error}`);
      failed.push(name);
    }
  }
  if (failed.length > 0) {
    throw new Error(`${failed.length} of ${cases.length} failed`);
  }
}
