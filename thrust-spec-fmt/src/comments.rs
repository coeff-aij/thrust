//! The comments of a region, which syn does not keep.
//!
//! A run of `//` comments on lines of their own belongs to the token after it, as verusfmt and
//! Prettier attach a comment to the node that follows it. The printer prints such a run on the
//! lines before that token where a line starts there in the broken layout (see [`crate::print`]);
//! a region with any other comment is kept as written.

use std::collections::HashMap;

use proc_macro2::{TokenStream, TokenTree};

use thrust_spec_syntax::regions::LineIndex;

/// The comment lines before each token that has some, by the token's byte offset.
pub(crate) type Comments = HashMap<usize, Vec<String>>;

/// The own-line comments of the region text `text`, by the offset of the token each run stands
/// before; `Err` with the reason where the region holds a comment the printer does not place: a
/// block comment, a comment after code on its line or on the region's first line, a `//~`
/// annotation of the ui tests (which counts lines), or one after the last token.
pub(crate) fn of(text: &str) -> Result<Comments, String> {
    let mut comments = Comments::new();
    let mut gap_start = 0;
    for (start, end) in token_spans(text)? {
        // The tokens of a doc comment (`#`, `[doc = ".."]`) all have the comment's span.
        if start < gap_start {
            gap_start = gap_start.max(end);
            continue;
        }
        let run = comments_in(text, gap_start, start)?;
        if !run.is_empty() {
            comments.insert(start, run);
        }
        gap_start = end;
    }
    if !comments_in(text, gap_start, text.len())?.is_empty() {
        return Err("a comment follows the last token".to_owned());
    }
    Ok(comments)
}

/// The comment runs of `text` with the index of the token each stands before, in order, to check
/// that formatting kept every comment before the same token.
pub(crate) fn by_token_index(text: &str) -> Result<Vec<(usize, Vec<String>)>, String> {
    let starts: Vec<usize> = token_spans(text)?.iter().map(|&(start, _)| start).collect();
    let mut runs = vec![];
    for (offset, run) in of(text)? {
        let index = starts.iter().position(|&start| start == offset);
        runs.push((index.ok_or("a comment stands before no token")?, run));
    }
    runs.sort();
    Ok(runs)
}

/// The `//` comments between `start` and `end`, where only whitespace and comments stand.
fn comments_in(text: &str, start: usize, end: usize) -> Result<Vec<String>, String> {
    let mut out = vec![];
    let mut at = start;
    loop {
        let rest = &text[at..end];
        let trimmed = rest.trim_start();
        at += rest.len() - trimmed.len();
        if trimmed.is_empty() {
            return Ok(out);
        }
        if trimmed.starts_with("/*") {
            return Err("it holds a block comment".to_owned());
        }
        if !trimmed.starts_with("//") {
            return Err("it holds text the lexer does not place in a token".to_owned());
        }
        let own_line = text[..at]
            .rfind('\n')
            .is_some_and(|newline| text[newline + 1..at].trim().is_empty());
        if !own_line {
            return Err("a comment follows code on its line".to_owned());
        }
        let len = trimmed.find('\n').unwrap_or(trimmed.len());
        let comment = trimmed[..len].trim_end();
        if comment.starts_with("//~") {
            return Err("it holds a `//~` annotation, which counts lines".to_owned());
        }
        out.push(comment.to_owned());
        at += len;
    }
}

/// The byte ranges of the tokens of `text`, delimiters included, in order.
fn token_spans(text: &str) -> Result<Vec<(usize, usize)>, String> {
    let stream: TokenStream = text.parse().map_err(|e| format!("it does not lex: {e}"))?;
    let lines = LineIndex::new(text);
    let mut spans = vec![];
    collect_spans(stream, &lines, &mut spans);
    spans.sort();
    Ok(spans)
}

fn collect_spans(stream: TokenStream, lines: &LineIndex<'_>, out: &mut Vec<(usize, usize)>) {
    let range = |span: proc_macro2::Span| (lines.offset(span.start()), lines.offset(span.end()));
    for tt in stream {
        match tt {
            TokenTree::Group(group) => {
                out.push(range(group.span_open()));
                collect_spans(group.stream(), lines, out);
                out.push(range(group.span_close()));
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {
                out.push(range(tt.span()))
            }
        }
    }
}
