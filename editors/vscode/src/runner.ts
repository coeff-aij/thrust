// Running Thrust on one file with the JSON report, and collecting what the run leaves. Nothing
// here depends on VS Code.

import { spawn } from "child_process";
import * as fs from "fs";
import * as os from "os";
import * as path from "path";

export interface RunConfig {
  /// The program and its leading arguments.
  command: string[];
  extraArgs: string[];
  env: Record<string, string>;
  /// THRUST_SPLIT; 0 solves one query.
  split: number;
  /// THRUST_SPLIT_GOALS, with a split: each part is one goal.
  splitGoals: boolean;
  /// THRUST_CACHE_DIR, absolute; empty keeps nothing.
  cacheDir: string;
  timeoutSecs: number;
}

/// A program to run.
export interface Command {
  program: string;
  /// The setting that names the program.
  setting: string;
  args: string[];
  /// The variables the run sets on top of the inherited environment.
  env: Record<string, string>;
  /// The inherited variables the run removes.
  unset?: string[];
  cwd: string;
}

export interface Invocation extends Command {
  reportFile: string;
}

export interface RunResult {
  invocation: Invocation;
  exitCode: number | null;
  signal: string | null;
  stderr: string;
  report: string;
  timedOut: boolean;
  cancelled: boolean;
  durationMs: number;
}

/// The variables of a run of Thrust with the JSON report, on top of `thrust.env`;
/// `THRUST_VERIFY_ONLY` empty, which selects everything.
export function thrustEnv(config: RunConfig): Record<string, string> {
  // A run of the whole checks every function, whatever thrust.env says; one of a function sets it.
  const env: Record<string, string> = { ...config.env, THRUST_REPORT: "1", THRUST_REPORT_FORMAT: "json", THRUST_VERIFY_ONLY: "" };
  if (config.split > 0) {
    env.THRUST_SPLIT = String(config.split);
    if (config.splitGoals) {
      env.THRUST_SPLIT_GOALS = "1";
    }
  }
  if (config.cacheDir !== "") {
    env.THRUST_CACHE_DIR = config.cacheDir;
  }
  return env;
}

/// What a run of `file` executes, with its output in `scratch`; with `selection`, of the functions
/// it names only (`THRUST_VERIFY_ONLY`). The file is passed relative to its directory, where the
/// run starts, so the report's spans name it as the editor does after resolving them against
/// that directory.
export function invocation(file: string, config: RunConfig, scratch: string, selection?: string): Invocation {
  const [program, ...leading] = config.command;
  if (!program) {
    throw new Error("thrust.command is empty");
  }
  const reportFile = path.join(scratch, "report.jsonl");
  const env: Record<string, string> = { ...thrustEnv(config), THRUST_REPORT_FILE: reportFile };
  if (selection !== undefined) {
    env.THRUST_VERIFY_ONLY = selection;
  }
  const args = [...leading, ...config.extraArgs, "--error-format=json", "--out-dir", scratch, path.basename(file)];
  return { program, setting: "thrust.command", args, env, cwd: path.dirname(file), reportFile };
}

/// Runs Thrust on `file`, or on the functions `selection` names; `signal` stops it (a newer run
/// of the same file).
export async function run(file: string, config: RunConfig, signal?: AbortSignal, selection?: string): Promise<RunResult> {
  const scratch = fs.mkdtempSync(path.join(os.tmpdir(), "thrust-vscode-"));
  try {
    const inv = invocation(file, config, scratch, selection);
    const started = Date.now();
    const outcome = await execute(inv, config.timeoutSecs, signal);
    return {
      invocation: inv,
      exitCode: outcome.exitCode,
      signal: outcome.signal,
      stderr: outcome.stderr,
      timedOut: outcome.timedOut,
      cancelled: outcome.cancelled,
      report: readIfPresent(inv.reportFile),
      durationMs: Date.now() - started,
    };
  } finally {
    fs.rmSync(scratch, { recursive: true, force: true });
  }
}

export interface Execution {
  /// Null when a signal stopped the program, or when it could not be started.
  exitCode: number | null;
  signal: string | null;
  stdout: string;
  stderr: string;
  timedOut: boolean;
  cancelled: boolean;
}

/// How long a stopped run has to exit after SIGTERM before it is killed.
const KILL_AFTER_MS = 3000;

/// Runs `command` in a process group of its own, which the time limit and `signal` stop as a
/// whole (cargo, the compilers it started and their solvers): SIGTERM, then SIGKILL to the group
/// after KILL_AFTER_MS, also when its first process has exited by then and others are left.
export function execute(command: Command, timeoutSecs: number, signal?: AbortSignal): Promise<Execution> {
  return new Promise((resolve) => {
    const child = spawn(command.program, command.args, {
      cwd: command.cwd,
      env: environment(command),
      stdio: ["ignore", "pipe", "pipe"],
      detached: true,
    });
    let stdout = "";
    let stderr = "";
    let timedOut = false;
    let cancelled = false;
    let killer: NodeJS.Timeout | undefined;
    const stop = () => {
      signalGroup(child.pid, "SIGTERM");
      killer ??= setTimeout(() => signalGroup(child.pid, "SIGKILL"), KILL_AFTER_MS);
      killer.unref();
    };
    const timer = setTimeout(() => {
      timedOut = true;
      stop();
    }, timeoutSecs * 1000);
    const onAbort = () => {
      cancelled = true;
      stop();
    };
    signal?.addEventListener("abort", onAbort);
    // Decoded by the stream, which keeps a character split between two chunks.
    child.stdout.setEncoding("utf8").on("data", (chunk: string) => (stdout += chunk));
    child.stderr.setEncoding("utf8").on("data", (chunk: string) => (stderr += chunk));
    const finish = (exitCode: number | null, by: string | null, extra = "") => {
      clearTimeout(timer);
      signal?.removeEventListener("abort", onAbort);
      resolve({ exitCode, signal: by, stdout, stderr: stderr + extra, timedOut, cancelled });
    };
    child.on("error", (err: NodeJS.ErrnoException) => finish(null, null, `${notStarted(command, err)}\n`));
    child.on("close", (code, by) => finish(code, by));
  });
}

/// Why a program did not start; bin/thrust-rustc-cargo says the same of a compiler not found.
function notStarted(command: Command, err: NodeJS.ErrnoException): string {
  return err.code === "ENOENT" && fs.existsSync(command.cwd)
    ? `error: \`${command.program}\` was not found; set ${command.setting} to its path`
    : `error: ${err.message}`;
}

function environment(command: Command): NodeJS.ProcessEnv {
  const env: NodeJS.ProcessEnv = { ...process.env, ...command.env };
  for (const name of command.unset ?? []) {
    delete env[name];
  }
  return env;
}

function signalGroup(pid: number | undefined, name: NodeJS.Signals): void {
  if (pid === undefined) {
    return;
  }
  try {
    process.kill(-pid, name);
  } catch {
    // The group has exited.
  }
}

export function readIfPresent(file: string): string {
  try {
    return fs.readFileSync(file, "utf8");
  } catch {
    return "";
  }
}
