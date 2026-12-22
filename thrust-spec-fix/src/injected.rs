//! Maps a span of the text the driver compiled to a byte range of the file, past the
//! `#[thrust_macros::context/*thrust-injected*/]` attributes the driver inserted.

use anyhow::{Context, Result};
use rustfix::diagnostics::DiagnosticSpan;
use std::ops::Range;

/// The attribute `src/context_inject.rs` inserts; its mark is `INJECTED_MARK` there.
pub const INJECTED_ATTRIBUTE: &str = "#[thrust_macros::context/*thrust-injected*/]";

/// The 1-based column in the file of the 1-based `column` of the line the compiler saw.
///
/// The driver puts an attribute before an item with a space after it, or at the end of the line
/// after a space; both kinds are removed from the part of the line before the column.
pub fn original_column(shown_line: &str, column: usize) -> usize {
    let before: String = shown_line.chars().take(column - 1).collect();
    let before = before.replace(&format!("{INJECTED_ATTRIBUTE} "), "");
    let before = before
        .strip_suffix(&format!(" {INJECTED_ATTRIBUTE}"))
        .unwrap_or(&before);
    before.chars().count() + 1
}

/// The byte offset in `source` of the 1-based `line` and the column of the line as shown.
fn original_offset(source: &str, line: usize, shown_line: &str, column: usize) -> Result<usize> {
    let mut lines = source.split_inclusive('\n');
    let before: usize = lines.by_ref().take(line - 1).map(str::len).sum();
    let text = lines
        .next()
        .with_context(|| format!("the file has no line {line}"))?;
    let within = text
        .char_indices()
        .nth(original_column(shown_line, column) - 1)
        .map_or(text.len(), |(offset, _)| offset);
    Ok(before + within)
}

/// The byte range of `span` in `source`; the span's own where it shows no line.
pub fn original_span(span: &DiagnosticSpan, source: &str) -> Result<Range<usize>> {
    let (Some(first), Some(last)) = (span.text.first(), span.text.last()) else {
        return Ok(span.byte_start as usize..span.byte_end as usize);
    };
    Ok(
        original_offset(source, span.line_start, &first.text, span.column_start)?
            ..original_offset(source, span.line_end, &last.text, span.column_end)?,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// The span of `columns` on `line`, whose shown text is `shown` (none: no shown line).
    fn span(line: usize, columns: (usize, usize), shown: Option<&str>) -> DiagnosticSpan {
        let text =
            shown.map(|text| json!({"text": text, "highlight_start": 0, "highlight_end": 0}));
        serde_json::from_value(json!({
            "file_name": "a.rs", "byte_start": 3, "byte_end": 5, "is_primary": true,
            "line_start": line, "line_end": line,
            "column_start": columns.0, "column_end": columns.1,
            "text": text.into_iter().collect::<Vec<_>>(),
            "label": null, "suggested_replacement": null, "suggestion_applicability": null,
            "expansion": null,
        }))
        .unwrap()
    }

    /// The text `original_span` selects for a one-line span of `shown` in the file `original`.
    fn selected(original: &str, shown: &str, line: usize, columns: (usize, usize)) -> String {
        let range = original_span(&span(line, columns, Some(shown)), original).unwrap();
        original[range].to_string()
    }

    #[test]
    fn attribute_before_the_item_on_the_line() {
        let original = "fn a() {}\nfn \u{e9}(x: u8) { !(a ==> b) }\n";
        let shown = format!("{INJECTED_ATTRIBUTE} fn \u{e9}(x: u8) {{ !(a ==> b) }}");
        let column = shown[..shown.find("!(").unwrap()].chars().count() + 1;
        assert_eq!(
            selected(original, &shown, 2, (column, column + 10)),
            "!(a ==> b)"
        );
    }

    #[test]
    fn attribute_at_the_end_of_the_line_before() {
        let original = "fn a() {}\nfn g(x: u8) { !(a ==> b) }\n";
        let shown = "fn g(x: u8) { !(a ==> b) }";
        assert_eq!(selected(original, shown, 2, (15, 25)), "!(a ==> b)");
    }

    #[test]
    fn span_without_a_shown_line_keeps_its_bytes() {
        assert_eq!(
            original_span(&span(1, (1, 1), None), "abcdef").unwrap(),
            3..5
        );
    }

    #[test]
    fn line_without_attribute_is_unchanged() {
        assert_eq!(original_column("fn f() {}", 4), 4);
    }

    #[test]
    fn marks_before_the_item_and_at_the_end_of_the_line() {
        let line = format!("{INJECTED_ATTRIBUTE} impl A {{ fn f() {{}} }} {INJECTED_ATTRIBUTE}");
        let n = INJECTED_ATTRIBUTE.len() + 1;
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
        assert_eq!(original_column(&line, line.len() + 1), 10);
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
        // the two forms `original_column` removes: before an item with a space after it, and at
        // the end of a line after a space
        assert!(driver.contains(r##"concat!("#[thrust_macros::context", injected_mark!(), "] ")"##));
        assert!(driver.contains(r#"format!(" {}", ATTRIBUTE.trim_end())"#));
    }
}
