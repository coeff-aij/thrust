// The runner: what it executes, and a run of a stand-in that replays a captured case.

import * as assert from "assert";
import * as fs from "fs";
import * as os from "os";
import * as path from "path";
import { test } from "node:test";
import { execute, invocation, run, RunConfig } from "../src/runner";

const fixtures = path.join(__dirname, "..", "..", "test", "fixtures");
const fake = path.join(__dirname, "..", "..", "test", "fake-thrust.js");

function config(command: string[], overrides: Partial<RunConfig> = {}): RunConfig {
  return { command, extraArgs: ["-Awarnings"], env: {}, split: 0, splitGoals: false, cacheDir: "", timeoutSecs: 30, ...overrides };
}

test("invocation: the report's variables, the split and the cache, the file relative to its directory", () => {
  const inv = invocation("/work/crate/src/main.rs", config(["rustup", "run", "tc", "thrust-rustc"], { split: 4, splitGoals: true, cacheDir: "/work/cache", env: { A: "1" } }), "/tmp/s");
  assert.strictEqual(inv.program, "rustup");
  assert.deepStrictEqual(inv.args, ["run", "tc", "thrust-rustc", "-Awarnings", "--error-format=json", "--out-dir", "/tmp/s", "main.rs"]);
  assert.strictEqual(inv.cwd, "/work/crate/src");
  assert.deepStrictEqual(inv.env, {
    A: "1",
    THRUST_REPORT: "1",
    THRUST_REPORT_FORMAT: "json",
    THRUST_VERIFY_ONLY: "",
    THRUST_REPORT_FILE: path.join("/tmp/s", "report.jsonl"),
    THRUST_SPLIT: "4",
    THRUST_SPLIT_GOALS: "1",
    THRUST_CACHE_DIR: "/work/cache",
  });
});

test("invocation: no split and no cache unless asked; a run of the whole selects everything", () => {
  const inv = invocation("/a/b.rs", config(["thrust-rustc"], { env: { THRUST_VERIFY_ONLY: "f" } }), "/tmp/s");
  assert.strictEqual(inv.env.THRUST_VERIFY_ONLY, "");
  assert.strictEqual(inv.env.THRUST_SPLIT, undefined);
  assert.strictEqual(inv.env.THRUST_CACHE_DIR, undefined);
});

test("run: the report file, standard error and the exit status of the run", async () => {
  const result = await run(path.join(fixtures, "unsafe.rs"), config([process.execPath, fake, path.join(fixtures, "split")]));
  assert.strictEqual(result.exitCode, 1);
  assert.strictEqual(result.timedOut, false);
  assert.match(result.report, /"kind":"part"/);
  assert.match(result.stderr, /verification error: Unsat/);
});

test("run: a missing report file reads as empty", async () => {
  const result = await run(path.join(fixtures, "broken.rs"), config([process.execPath, fake, path.join(fixtures, "broken")]));
  assert.strictEqual(result.exitCode, 1);
  assert.strictEqual(result.report, "");
});

test("run: stopped at the time limit", async () => {
  const result = await run(path.join(fixtures, "safe.rs"), config([process.execPath, "-e", "setTimeout(() => {}, 10000)", "--"], { extraArgs: [], timeoutSecs: 0.2 }));
  assert.strictEqual(result.timedOut, true);
});

test("run: a command that does not exist is an exit without status", async () => {
  const result = await run(path.join(fixtures, "safe.rs"), config(["/nonexistent/thrust-rustc"]));
  assert.strictEqual(result.exitCode, null);
  assert.strictEqual(result.stderr, "error: `/nonexistent/thrust-rustc` was not found; set thrust.command to its path\n");
});

test("execute: a program not found names its setting, a directory not there does not; the signal that stopped one", async () => {
  const command = { program: "/nonexistent/cargo", setting: "thrust.cargoCommand", args: [], env: {}, cwd: fixtures };
  assert.strictEqual((await execute(command, 5)).stderr, "error: `/nonexistent/cargo` was not found; set thrust.cargoCommand to its path\n");
  assert.match((await execute({ ...command, program: process.execPath, cwd: "/nonexistent" }, 5)).stderr, /^error: spawn .*ENOENT\n$/);
  const killed = await execute({ ...command, program: process.execPath, args: ["-e", "process.kill(process.pid, 'SIGKILL')"] }, 5);
  assert.deepStrictEqual([killed.exitCode, killed.signal], [null, "SIGKILL"]);
});

test("execute: a character written in two pieces is read whole", async () => {
  const script = path.join(fs.mkdtempSync(path.join(os.tmpdir(), "thrust-runner-")), "pieces.js");
  fs.writeFileSync(script, 'const b = Buffer.from("∧"); process.stdout.write(b.subarray(0, 1)); setTimeout(() => process.stdout.write(b.subarray(1)), 100);');
  const command = { program: process.execPath, setting: "", args: [script], env: {}, cwd: fixtures };
  assert.strictEqual((await execute(command, 5)).stdout, "∧");
  fs.rmSync(path.dirname(script), { recursive: true });
});

test("invocation: a selection sets THRUST_VERIFY_ONLY", () => {
  const inv = invocation("/a/b.rs", config(["thrust-rustc"]), "/tmp/s", "m::Pair::twice");
  assert.strictEqual(inv.env.THRUST_VERIFY_ONLY, "m::Pair::twice");
});

test("run: a run ignoring SIGTERM at the time limit is killed", async () => {
  const started = Date.now();
  const ignoring = [process.execPath, "-e", "process.on('SIGTERM', () => {}); setTimeout(() => {}, 20000)", "--"];
  const result = await run(path.join(fixtures, "safe.rs"), config(ignoring, { extraArgs: [], timeoutSecs: 0.2 }));
  assert.strictEqual(result.timedOut, true);
  assert.ok(Date.now() - started < 10000, `${Date.now() - started} ms`);
});
