//! Compiles the crate with the lints on and applies the suggestions in rounds.

use crate::apply::apply_edits;
use crate::edits::{collect_edits, LINT_CODES};
use anyhow::{bail, Context, Result};
use rustfix::Replacement;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const MAX_ROUNDS: usize = 10;

/// The stand-in solver that answers `sat` to every query, found in the source tree this crate was
/// built from.
fn answer_sat() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../scripts/answer-sat.sh")
}

/// The compiler to run and the crate it compiles.
pub struct Compilation {
    /// `<thrust-rustc>` followed by the rustc arguments.
    pub command: Vec<String>,
    pub source_dirs: Vec<PathBuf>,
}

impl Compilation {
    /// The command with the JSON output and the two lints turned on.
    fn lint_command(&self) -> Command {
        let mut command = Command::new(&self.command[0]);
        command.arg("--error-format=json");
        command.args(LINT_CODES.map(|code| format!("-W{code}")));
        command.args(&self.command[1..]);
        command.env("THRUST_SOLVER", answer_sat());
        command
    }

    /// The edits of the lints; fails if the compilation does not succeed.
    fn edits(&self) -> Result<Vec<Replacement>> {
        let output = self
            .lint_command()
            .output()
            .with_context(|| format!("cannot run {}", self.command[0]))?;
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !output.status.success() {
            let tail: String = stderr
                .chars()
                .rev()
                .take(2000)
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .collect();
            bail!(
                "the compilation exited with {}; edits of earlier rounds stay applied, none was \
                 made in this one\n{tail}",
                output.status
            );
        }
        collect_edits(&stderr, &self.source_dirs)
    }

    /// The edits of the first round, as `file:start-end replacement` lines.
    pub fn list_edits(&self) -> Result<Vec<String>> {
        Ok(self.edits()?.iter().map(describe).collect())
    }

    /// Applies rounds of edits; whether a compilation brought none within `MAX_ROUNDS`.
    fn apply_in_rounds(&self) -> Result<bool> {
        for _ in 0..MAX_ROUNDS {
            let edits = self.edits()?;
            if edits.is_empty() {
                return Ok(true);
            }
            apply_edits(&edits)?;
        }
        Ok(false)
    }

    /// After `MAX_ROUNDS` rounds one more compilation must bring no suggestion.
    fn check_no_suggestions_remain(&self) -> Result<()> {
        if !self.edits()?.is_empty() {
            bail!(
                "suggestions remain after {MAX_ROUNDS} rounds; the edits of those rounds stay \
                 applied (each is a valid rewrite)"
            );
        }
        Ok(())
    }

    /// Rewrites the sources until a compilation brings no suggestion.
    pub fn apply(&self) -> Result<()> {
        if self.apply_in_rounds()? {
            return Ok(());
        }
        self.check_no_suggestions_remain()
    }
}

fn describe(edit: &Replacement) -> String {
    let snippet = &edit.snippet;
    format!(
        "{}:{}-{} {:?}",
        snippet.file_name, snippet.range.start, snippet.range.end, edit.replacement
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A compilation whose compiler is a shell script with the body `script`.
    fn compilation(script: &str) -> (tempfile::TempDir, Compilation) {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        let compiler = dir.path().join("fake-rustc");
        std::fs::write(&compiler, format!("#!/bin/sh\n{script}\n")).unwrap();
        std::fs::set_permissions(&compiler, std::fs::Permissions::from_mode(0o755)).unwrap();
        let command = vec![compiler.to_string_lossy().into_owned()];
        (
            dir,
            Compilation {
                command,
                source_dirs: vec![],
            },
        )
    }

    #[test]
    fn stand_in_solver_exists() {
        assert!(answer_sat().is_file());
    }

    #[test]
    fn non_zero_exit_stops_the_run() {
        let (_dir, compilation) = compilation("echo panicked >&2; exit 101");
        let message = compilation.edits().unwrap_err().to_string();
        assert!(
            message.contains("101") && message.contains("panicked"),
            "{message}"
        );
    }

    #[test]
    fn success_without_diagnostics_has_no_edits() {
        let (_dir, compilation) = compilation("exit 0");
        assert!(compilation.edits().unwrap().is_empty());
    }

    #[test]
    fn missing_compiler_is_reported() {
        let compilation = Compilation {
            command: vec!["/nonexistent/thrust-rustc".into()],
            source_dirs: vec![],
        };
        assert!(compilation.edits().is_err());
    }
}
