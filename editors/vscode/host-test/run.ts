// Runs suite.ts in the extension host of a real VS Code, with the extension loaded from this
// directory and a copy of the fixture files as the workspace folder. Without a display it needs a
// virtual one: `xvfb-run -a npm run test:host`.
//
// VS Code is downloaded to .vscode-test at the version below, or is the one VSCODE_EXECUTABLE names
// (`/usr/share/code/code`). Thrust is replayed from the captured fixtures, or is the
// `thrust-rustc` THRUST_RUSTC names, run through rustup.

import * as fs from "fs";
import * as os from "os";
import * as path from "path";
import { runTests } from "@vscode/test-electron";

/// The version downloaded, so that a new release does not change what a commit is tested with.
const VSCODE_VERSION = "1.151.1";

const here = path.join(__dirname, "..", "..");

async function main(): Promise<void> {
  const scratch = fs.mkdtempSync(path.join(os.tmpdir(), "thrust-host-"));
  const workspace = path.join(scratch, "workspace");
  fs.mkdirSync(workspace);
  for (const file of ["safe.rs", "unsafe.rs"]) {
    fs.copyFileSync(path.join(here, "test", "fixtures", file), path.join(workspace, file));
  }
  try {
    await runTests({
      version: VSCODE_VERSION,
      vscodeExecutablePath: process.env.VSCODE_EXECUTABLE,
      extensionDevelopmentPath: here,
      extensionTestsPath: path.join(__dirname, "suite.js"),
      launchArgs: [
        workspace,
        "--disable-extensions",
        "--disable-workspace-trust",
        `--user-data-dir=${path.join(scratch, "user")}`,
        `--extensions-dir=${path.join(scratch, "extensions")}`,
      ],
    });
  } finally {
    fs.rmSync(scratch, { recursive: true, force: true });
  }
}

main().catch((error) => {
  console.error(error);
  process.exitCode = 1;
});
