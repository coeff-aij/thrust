//! Compiles the crate with the lints on and applies the suggestions in rounds.

use crate::edits::{collect_edits, LINT_CODES};
use anyhow::{bail, Context, Result};
use rustfix::{CodeFix, Error, Replacement, Solution, Suggestion};
use std::io::Write;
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
    /// The edits of the lints; fails if the compilation does not succeed.
    pub fn edits(&self) -> Result<Vec<Replacement>> {
        let output = Command::new(&self.command[0])
            .arg("--error-format=json")
            .args(LINT_CODES.map(|code| format!("-W{code}")))
            .args(&self.command[1..])
            .env("THRUST_SOLVER", answer_sat())
            .output()
            .with_context(|| format!("cannot run {}", self.command[0]))?;
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !output.status.success() {
            let skipped = stderr.chars().count().saturating_sub(2000);
            let tail: String = stderr.chars().skip(skipped).collect();
            bail!(
                "the compilation exited with {}; edits of earlier rounds stay applied, none was \
                 made in this one\n{tail}",
                output.status
            );
        }
        collect_edits(&stderr, &self.source_dirs)
    }

    /// Rewrites the sources until a compilation brings no suggestion.
    pub fn apply(&self) -> Result<()> {
        for _ in 0..MAX_ROUNDS {
            let edits = self.edits()?;
            if edits.is_empty() {
                return Ok(());
            }
            apply_edits(&edits)?;
        }
        if !self.edits()?.is_empty() {
            bail!(
                "suggestions remain after {MAX_ROUNDS} rounds; the edits of those rounds stay \
                 applied (each is a valid rewrite)"
            );
        }
        Ok(())
    }
}

/// The text of `source` with the edits applied from the last to the first. An edit that overlaps
/// one applied before it is skipped: the compilation of the next round suggests it again. Any
/// other error of rustfix (a range outside the text) is returned.
pub fn apply_to_text(source: &str, edits: &[Replacement]) -> Result<Option<String>> {
    let mut fix = CodeFix::new(source);
    for edit in edits.iter().rev() {
        let solution = Solution {
            message: String::new(),
            replacements: vec![edit.clone()],
        };
        let applied = fix.apply(&Suggestion {
            message: String::new(),
            snippets: vec![],
            solutions: vec![solution],
        });
        match applied {
            Err(Error::AlreadyReplaced | Error::MaybeAlreadyReplaced(_)) | Ok(()) => {}
            Err(other) => return Err(other.into()),
        }
    }
    Ok(fix.modified().then(|| fix.finish()).transpose()?)
}

/// Replaces the file by `data` through a temporary file in its directory.
fn rewrite(file: &Path, data: &str) -> Result<()> {
    let mut out = tempfile::NamedTempFile::new_in(file.parent().unwrap_or(Path::new(".")))?;
    out.write_all(data.as_bytes())?;
    out.persist(file)?;
    Ok(())
}

/// Applies the edits, sorted by file and range, to their files.
pub fn apply_edits(edits: &[Replacement]) -> Result<()> {
    for file_edits in edits.chunk_by(|a, b| a.snippet.file_name == b.snippet.file_name) {
        let file = Path::new(&file_edits[0].snippet.file_name);
        if let Some(fixed) = apply_to_text(&std::fs::read_to_string(file)?, file_edits)? {
            rewrite(file, &fixed)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustfix::{LinePosition, LineRange, Snippet};

    fn edit(start: usize, end: usize, text: &str) -> Replacement {
        let position = LinePosition { line: 1, column: 1 };
        Replacement {
            snippet: Snippet {
                file_name: "a.rs".into(),
                line_range: LineRange {
                    start: position,
                    end: position,
                },
                range: start..end,
            },
            replacement: text.into(),
        }
    }

    #[test]
    fn edits_apply_from_the_end() {
        let edits = [edit(0, 1, "X"), edit(3, 5, "YY")];
        assert_eq!(apply_to_text("abcdef", &edits).unwrap().unwrap(), "XbcYYf");
    }

    #[test]
    fn overlapping_edit_is_skipped() {
        let edits = [edit(1, 4, "X"), edit(2, 3, "Y")];
        assert_eq!(apply_to_text("abcdef", &edits).unwrap().unwrap(), "abYdef");
    }

    #[test]
    fn no_edit_leaves_the_file_unwritten() {
        assert_eq!(apply_to_text("abc", &[]).unwrap(), None);
    }

    #[test]
    fn edits_are_written_to_the_file() {
        let dir = tempfile::tempdir().unwrap();
        let file = std::fs::canonicalize(dir.path()).unwrap().join("a.rs");
        std::fs::write(&file, "abcdef").unwrap();
        let mut replacement = edit(0, 1, "X");
        replacement.snippet.file_name = file.to_string_lossy().into_owned();
        apply_edits(&[replacement]).unwrap();
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "Xbcdef");
    }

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
