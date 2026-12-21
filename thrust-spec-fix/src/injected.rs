//! Maps a span of the text the driver compiled to a byte range of the file, past the
//! `#[thrust_macros::context/*thrust-injected*/]` attributes the driver inserted.

use anyhow::{Context, Result};
use rustfix::diagnostics::DiagnosticSpanLine;
use std::ops::Range;

/// The attribute `src/context_inject.rs` inserts; its mark is `INJECTED_MARK` there.
pub const INJECTED_ATTRIBUTE: &str = "#[thrust_macros::context/*thrust-injected*/]";

/// The (start, length) of each attribute the driver inserted in `line`, in characters.
///
/// One stands before an item with a space after it, or at the end of the line after a space; a
/// line can hold both kinds.
pub fn injected_ranges(line: &str) -> Vec<(usize, usize)> {
    let body = line.trim_end_matches(['\r', '\n']);
    let length = INJECTED_ATTRIBUTE.chars().count() + 1;
    let mut ranges = Vec::new();
    for (at, _) in body.match_indices(INJECTED_ATTRIBUTE) {
        let end = at + INJECTED_ATTRIBUTE.len();
        let start = body[..at].chars().count();
        if body[end..].starts_with(' ') {
            ranges.push((start, length));
        } else if end == body.len() && body[..at].ends_with(' ') {
            ranges.push((start - 1, length));
        }
    }
    ranges
}

/// The 1-based column in the file of the 1-based `column` of the line the compiler saw.
pub fn original_column(shown_line: &str, column: usize) -> usize {
    let before = column.saturating_sub(1);
    let removed: usize = injected_ranges(shown_line)
        .into_iter()
        .map(|(start, length)| length.min(before.saturating_sub(start)))
        .sum();
    column - removed
}

/// The byte offset in `source` of the 1-based `line` and character `column`.
fn original_offset(source: &str, line: usize, column: usize) -> Result<usize> {
    let mut lines = source.split_inclusive('\n');
    let before: usize = lines.by_ref().take(line - 1).map(str::len).sum();
    let text = lines
        .next()
        .with_context(|| format!("the file has no line {line}"))?;
    let within = text
        .char_indices()
        .nth(column - 1)
        .map_or(text.len(), |(offset, _)| offset);
    Ok(before + within)
}

/// The position of a span of the compiled text.
pub struct ShownSpan<'a> {
    pub line_start: usize,
    pub column_start: usize,
    pub line_end: usize,
    pub column_end: usize,
    /// The lines the span covers, as the compiler showed them.
    pub text: &'a [DiagnosticSpanLine],
    /// The byte range the compiler reported, used where no line is shown.
    pub bytes: Range<usize>,
}

/// The byte range of `span` in `source`; the span's own where it shows no line.
pub fn original_span(span: &ShownSpan, source: &str) -> Result<Range<usize>> {
    let (Some(first), Some(last)) = (span.text.first(), span.text.last()) else {
        return Ok(span.bytes.clone());
    };
    let start_column = original_column(&first.text, span.column_start);
    let end_column = original_column(&last.text, span.column_end);
    Ok(original_offset(source, span.line_start, start_column)?
        ..original_offset(source, span.line_end, end_column)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shown_line(text: &str) -> DiagnosticSpanLine {
        DiagnosticSpanLine {
            text: text.to_string(),
            highlight_start: 0,
            highlight_end: 0,
        }
    }

    /// The range `original_span` gives for a one-line span of `shown` in a file `original`.
    fn range_of(original: &str, shown: &str, line: usize, columns: (usize, usize)) -> String {
        let text = [shown_line(shown)];
        let span = ShownSpan {
            line_start: line,
            column_start: columns.0,
            line_end: line,
            column_end: columns.1,
            text: &text,
            bytes: 999..999,
        };
        let range = original_span(&span, original).unwrap();
        original[range].to_string()
    }

    #[test]
    fn attribute_before_the_item_on_the_line() {
        let original = "fn a() {}\nfn \u{e9}(x: u8) { !(a ==> b) }\n";
        let shown = format!("{INJECTED_ATTRIBUTE} fn \u{e9}(x: u8) {{ !(a ==> b) }}");
        let column = shown.find("!(").unwrap();
        let column = shown[..column].chars().count() + 1;
        assert_eq!(
            range_of(original, &shown, 2, (column, column + 10)),
            "!(a ==> b)"
        );
    }

    #[test]
    fn attribute_at_the_end_of_the_line_before() {
        let original = "fn a() {}\nfn g(x: u8) { !(a ==> b) }\n";
        let shown = "fn g(x: u8) { !(a ==> b) }";
        assert_eq!(range_of(original, shown, 2, (15, 25)), "!(a ==> b)");
    }

    #[test]
    fn span_without_a_shown_line_keeps_its_bytes() {
        let span = ShownSpan {
            line_start: 1,
            column_start: 1,
            line_end: 1,
            column_end: 1,
            text: &[],
            bytes: 3..5,
        };
        assert_eq!(original_span(&span, "abcdef").unwrap(), 3..5);
    }

    #[test]
    fn line_without_attribute_is_unchanged() {
        assert_eq!(injected_ranges("fn f() {}"), []);
        assert_eq!(original_column("fn f() {}", 4), 4);
    }

    #[test]
    fn marks_before_the_item_and_at_the_end_of_the_line() {
        let line = format!("{INJECTED_ATTRIBUTE} impl A {{ fn f() {{}} }} {INJECTED_ATTRIBUTE}");
        let n = INJECTED_ATTRIBUTE.len() + 1;
        let end = line.len() - n;
        assert_eq!(injected_ranges(&line), [(0, n), (end, n)]);
        // a column after the leading mark and before the trailing one
        assert_eq!(original_column(&line, n + 5), 5);
        // a column after both marks (the end of the line)
        assert_eq!(
            original_column(&line, line.len() + 1),
            line.len() + 1 - 2 * n
        );
    }

    #[test]
    fn attribute_at_the_end_of_the_line() {
        let line = format!("fn a() {{}} {INJECTED_ATTRIBUTE}");
        assert_eq!(original_column(&line, 5), 5);
        assert_eq!(injected_ranges(&line), [(9, INJECTED_ATTRIBUTE.len() + 1)]);
    }

    #[test]
    fn mark_is_the_one_of_the_driver() {
        let driver = include_str!("../../src/context_inject.rs");
        let mark = INJECTED_ATTRIBUTE
            .split_once("context")
            .unwrap()
            .1
            .trim_end_matches(']');
        assert!(driver.contains(&format!("\"{mark}\"")));
    }
}
