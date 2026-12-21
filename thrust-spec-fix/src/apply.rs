//! Writes edits into the files they belong to.

use anyhow::Result;
use rustfix::{CodeFix, Replacement, Solution, Suggestion};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;

/// The edits of each file, from the end of the file to its start.
fn group_by_file(edits: &[Replacement]) -> BTreeMap<&str, Vec<&Replacement>> {
    let mut by_file: BTreeMap<&str, Vec<&Replacement>> = BTreeMap::new();
    for edit in edits {
        by_file
            .entry(&edit.snippet.file_name)
            .or_default()
            .push(edit);
    }
    for file_edits in by_file.values_mut() {
        file_edits.sort_by_key(|edit| {
            std::cmp::Reverse((edit.snippet.range.start, edit.snippet.range.end))
        });
    }
    by_file
}

fn suggestion_of(edit: &Replacement) -> Suggestion {
    Suggestion {
        message: String::new(),
        snippets: vec![],
        solutions: vec![Solution {
            message: String::new(),
            replacements: vec![edit.clone()],
        }],
    }
}

/// The text of `source` with the edits applied, from the end. An edit that overlaps one applied
/// before it is skipped: the compilation of the next round suggests it again.
pub fn apply_to_text(source: &str, edits: &[&Replacement]) -> Result<Option<String>> {
    let mut fix = CodeFix::new(source);
    for edit in edits {
        let _ = fix.apply(&suggestion_of(edit));
    }
    Ok(fix.modified().then(|| fix.finish()).transpose()?)
}

/// Replaces the file by `data` through a temporary file in its directory.
fn rewrite(file: &Path, data: &str) -> Result<()> {
    let directory = file.parent().unwrap_or(Path::new("."));
    let mut out = tempfile::NamedTempFile::new_in(directory)?;
    out.write_all(data.as_bytes())?;
    out.persist(file)?;
    Ok(())
}

/// Applies the edits to their files.
pub fn apply_edits(edits: &[Replacement]) -> Result<()> {
    for (file, file_edits) in group_by_file(edits) {
        let source = std::fs::read_to_string(file)?;
        if let Some(fixed) = apply_to_text(&source, &file_edits)? {
            rewrite(Path::new(file), &fixed)?;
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

    fn apply(source: &str, edits: &[Replacement]) -> String {
        let by_file = group_by_file(edits);
        apply_to_text(source, &by_file["a.rs"]).unwrap().unwrap()
    }

    #[test]
    fn edits_apply_from_the_end() {
        assert_eq!(
            apply("abcdef", &[edit(0, 1, "X"), edit(3, 5, "YY")]),
            "XbcYYf"
        );
    }

    #[test]
    fn overlapping_edit_is_skipped() {
        assert_eq!(
            apply("abcdef", &[edit(1, 4, "X"), edit(2, 3, "Y")]),
            "abYdef"
        );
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
}
