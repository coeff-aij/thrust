//! The edits the spec-style lints suggest in a compiler's JSON diagnostics.

use crate::injected::{original_span, ShownSpan};
use anyhow::Result;
use rustfix::diagnostics::{Applicability, DiagnosticCode, DiagnosticSpanLine};
use rustfix::{LinePosition, LineRange, Replacement, Snippet};
use serde::de::IgnoredAny;
use serde::Deserialize;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

pub const LINT_CODES: [&str; 2] = ["thrust::negated_implication", "thrust::noncanonical_bounds"];

/// The part of a diagnostic the fixer reads. rustfix's own `Diagnostic` hides the macro
/// expansion of a span, which the filter needs, so the fields are declared here and the types of
/// the leaves are rustfix's.
#[derive(Deserialize)]
pub struct Diagnostic {
    #[serde(rename = "$message_type")]
    message_type: Option<String>,
    code: Option<DiagnosticCode>,
    #[serde(default)]
    children: Vec<Child>,
}

#[derive(Deserialize)]
struct Child {
    #[serde(default)]
    spans: Vec<Span>,
}

#[derive(Deserialize)]
struct Span {
    file_name: String,
    byte_start: usize,
    byte_end: usize,
    line_start: usize,
    line_end: usize,
    column_start: usize,
    column_end: usize,
    #[serde(default)]
    text: Vec<DiagnosticSpanLine>,
    suggested_replacement: Option<String>,
    suggestion_applicability: Option<Applicability>,
    expansion: Option<IgnoredAny>,
}

/// The diagnostics among the lines of the compiler's stderr; other lines are skipped.
pub fn parse_diagnostics(stderr: &str) -> Vec<Diagnostic> {
    stderr
        .lines()
        .filter(|line| line.starts_with('{'))
        .filter_map(|line| serde_json::from_str::<Diagnostic>(line).ok())
        .filter(|diagnostic| diagnostic.message_type.as_deref() == Some("diagnostic"))
        .collect()
}

/// The text of the files the edits are placed in; each is read once.
#[derive(Default)]
pub struct Sources(HashMap<PathBuf, String>);

impl Sources {
    fn read(&mut self, file: &Path) -> Result<&str> {
        if !self.0.contains_key(file) {
            self.0
                .insert(file.to_path_buf(), std::fs::read_to_string(file)?);
        }
        Ok(&self.0[file])
    }
}

/// The real path of `file` if it is a real file under one of the source directories.
fn real_file_inside(file: &str, source_dirs: &[PathBuf]) -> Option<PathBuf> {
    let path = std::fs::canonicalize(file).ok()?;
    let inside = path.is_file() && source_dirs.iter().any(|dir| path.starts_with(dir));
    inside.then_some(path)
}

/// Whether a span carries a suggestion that is safe to apply.
fn is_machine_applicable(span: &Span) -> bool {
    span.suggestion_applicability == Some(Applicability::MachineApplicable)
        && span.expansion.is_none()
}

fn replacement_of(
    span: &Span,
    file: &Path,
    sources: &mut Sources,
    text: String,
) -> Result<Replacement> {
    let shown = ShownSpan {
        line_start: span.line_start,
        column_start: span.column_start,
        line_end: span.line_end,
        column_end: span.column_end,
        text: &span.text,
        bytes: span.byte_start..span.byte_end,
    };
    let range = original_span(&shown, sources.read(file)?)?;
    Ok(Replacement {
        snippet: Snippet {
            file_name: file.to_string_lossy().into_owned(),
            line_range: LineRange {
                start: LinePosition {
                    line: span.line_start,
                    column: span.column_start,
                },
                end: LinePosition {
                    line: span.line_end,
                    column: span.column_end,
                },
            },
            range,
        },
        replacement: text,
    })
}

/// The edits a spec-lint diagnostic offers.
pub fn lint_edits(
    diagnostic: &Diagnostic,
    source_dirs: &[PathBuf],
    sources: &mut Sources,
) -> Result<Vec<Replacement>> {
    let is_lint = diagnostic
        .code
        .as_ref()
        .is_some_and(|code| LINT_CODES.contains(&code.code.as_str()));
    if !is_lint {
        return Ok(vec![]);
    }
    let mut edits = Vec::new();
    for span in diagnostic.children.iter().flat_map(|child| &child.spans) {
        let Some(text) = &span.suggested_replacement else {
            continue;
        };
        if !is_machine_applicable(span) {
            continue;
        }
        let Some(file) = real_file_inside(&span.file_name, source_dirs) else {
            continue;
        };
        edits.push(replacement_of(span, &file, sources, text.clone())?);
    }
    Ok(edits)
}

/// The edits of all the diagnostics, without duplicates, in the order of file, range, text.
pub fn collect_edits(stderr: &str, source_dirs: &[PathBuf]) -> Result<Vec<Replacement>> {
    let mut sources = Sources::default();
    let mut edits = HashSet::new();
    for diagnostic in parse_diagnostics(stderr) {
        edits.extend(lint_edits(&diagnostic, source_dirs, &mut sources)?);
    }
    let mut edits: Vec<_> = edits.into_iter().collect();
    edits.sort_by(|a, b| sort_key(a).cmp(&sort_key(b)));
    Ok(edits)
}

fn sort_key(edit: &Replacement) -> (&str, usize, usize, &str) {
    let snippet = &edit.snippet;
    (
        &snippet.file_name,
        snippet.range.start,
        snippet.range.end,
        &edit.replacement,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    struct Fixture {
        dir: tempfile::TempDir,
        file: PathBuf,
    }

    fn fixture(content: &str) -> Fixture {
        let dir = tempfile::tempdir().unwrap();
        let file = std::fs::canonicalize(dir.path()).unwrap().join("a.rs");
        std::fs::write(&file, content).unwrap();
        Fixture { dir, file }
    }

    impl Fixture {
        fn source_dirs(&self) -> Vec<PathBuf> {
            vec![std::fs::canonicalize(self.dir.path()).unwrap()]
        }

        /// The edits of one diagnostic with a suggestion of bytes 1..2 of the file `file_name`.
        fn edits(&self, diagnostic: serde_json::Value) -> Vec<Replacement> {
            let diagnostic: Diagnostic = serde_json::from_value(diagnostic).unwrap();
            lint_edits(&diagnostic, &self.source_dirs(), &mut Sources::default()).unwrap()
        }
    }

    fn diagnostic(
        code: Option<&str>,
        file: &Path,
        expansion: bool,
        applicability: &str,
    ) -> serde_json::Value {
        json!({
            "$message_type": "diagnostic",
            "code": code.map(|code| json!({"code": code, "explanation": null})),
            "children": [{"spans": [{
                "file_name": file,
                "byte_start": 1, "byte_end": 2,
                "line_start": 1, "line_end": 1, "column_start": 2, "column_end": 3,
                "text": [],
                "suggested_replacement": "r",
                "suggestion_applicability": applicability,
                "expansion": expansion.then(|| json!({})),
            }]}],
        })
    }

    #[test]
    fn lint_suggestion_is_taken() {
        let fixture = fixture("abc");
        for code in LINT_CODES {
            let edits = fixture.edits(diagnostic(
                Some(code),
                &fixture.file,
                false,
                "MachineApplicable",
            ));
            assert_eq!(edits.len(), 1);
            assert_eq!(edits[0].snippet.range, 1..2);
            assert_eq!(edits[0].replacement, "r");
        }
    }

    #[test]
    fn other_lint_is_left_untouched() {
        let fixture = fixture("abc");
        for code in [Some("unused_mut"), Some("unused_parens"), None] {
            assert!(fixture
                .edits(diagnostic(code, &fixture.file, false, "MachineApplicable"))
                .is_empty());
        }
    }

    #[test]
    fn unsafe_spans_are_left_untouched() {
        let fixture = fixture("abc");
        let lint = Some("thrust::noncanonical_bounds");
        assert!(fixture
            .edits(diagnostic(lint, &fixture.file, true, "MachineApplicable"))
            .is_empty());
        let missing = Path::new("/nonexistent/std.rs");
        assert!(fixture
            .edits(diagnostic(lint, missing, false, "MachineApplicable"))
            .is_empty());
        assert!(fixture
            .edits(diagnostic(lint, &fixture.file, false, "MaybeIncorrect"))
            .is_empty());
    }

    #[test]
    fn file_outside_the_source_directories_is_left_untouched() {
        let source = fixture("abc");
        let elsewhere = fixture("abc");
        let lint = Some("thrust::negated_implication");
        let diagnostic = diagnostic(lint, &elsewhere.file, false, "MachineApplicable");
        assert!(source.edits(diagnostic).is_empty());
    }

    #[test]
    fn malformed_and_non_diagnostic_lines_are_skipped() {
        let good = json!({"$message_type": "diagnostic", "level": "warning"}).to_string();
        let artifact = json!({"$message_type": "artifact"}).to_string();
        let stderr = ["plain text", "{not json", &artifact, &good].join("\n");
        assert_eq!(parse_diagnostics(&stderr).len(), 1);
    }
}
