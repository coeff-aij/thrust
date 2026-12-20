//! Formats the specifications Thrust reads in a Rust source file, and nothing else.
//!
//! A specification is written inside an attribute or a macro call, where rustfmt leaves the text
//! as it is. The regions formatted are the arguments of `#[thrust_macros::requires]`, `ensures`
//! and `variant`, of `thrust_macros::invariant!`, `partial_invariant!`, `proof_assert!`,
//! `assume!`, `ghost!` and `use_lemma!`, the `requires(..)` and `ensures(..)` of a `block_contract!` (its block is code and stays), and the
//! body of a `#[thrust_macros::predicate]` or `logic` function that is one expression. A bare
//! name counts where the file imports it from `thrust_macros`.
//!
//! As verusfmt does for `verus!`, a region is parsed and printed by a printer of its own
//! ([`print`]), at the width of rustfmt's default. `==>`, which is not Rust, is parsed as `>>=`,
//! the operator of the same width that binds as loosely and also to the right.
//!
//! A run of `//` comments on lines of their own stays before the token it stands before, on
//! lines of its own ([`comments`]). A region is kept as written, silently, where the printer does
//! not lay it out: it holds another comment or one where no line starts, a real `>>=` (which
//! stands for `==>` while formatting), or an attribute on an expression; it is indented by tabs or ends with a trailing comma; a leaf the printer prints as
//! written (a path, a literal, a macro call, a struct literal, a type) spans several lines; it
//! holds a form the printer does not lay out (`match`, a range, a closure with generic
//! parameters); or syn does not parse it. As with Prettier's `--debug-check`, the checks that the
//! result differs from the text only in whitespace and the parentheses it adds run on request
//! ([`format_source`] with `debug_check`, the command's `--debug-check`), and a region failing one
//! is kept as written (that its comments stay, in order, is checked on every run); the regions kept are reported, with the reason, then only. The tests run
//! the checks over the ui test sources.
//!
//! The layout of binary operators, with the parentheses the printer adds around an operand, is
//! stated in the documentation of [`print`]. The parentheses it adds are the only tokens it adds,
//! and the token check accepts exactly those, in the places it allows.

mod comments;
mod implication;
mod print;

pub use implication::{negated_implications, Implication};

use proc_macro2::{LineColumn, Spacing, TokenStream, TokenTree};
use syn::visit::Visit;

/// The width of a line, rustfmt's default `max_width`.
pub const WIDTH: usize = 100;

/// Stand in the printer's output for the parentheses it adds around an operand, so that the
/// token check can tell them from the tokens of the source (private-use characters, which no
/// source in a region has).
pub(crate) const GROUP_OPEN: &str = "\u{e000}";
pub(crate) const GROUP_CLOSE: &str = "\u{e001}";
const GROUP_OPEN_CHAR: char = '\u{e000}';
const GROUP_CLOSE_CHAR: char = '\u{e001}';

/// A region is laid out in one pass to the layout it keeps in the next. Formatting a region can
/// move another on the same line, though, so a file is formatted again until it settles, at most
/// this many times.
const MAX_PASSES: usize = 4;

/// Starts the reason of every region that fails a check of `--debug-check`.
pub const CHECK_FAILED: &str = "debug check failed: ";

/// Starts the reason of a region the printer broke, in any mode.
pub const PRINTER_FAILED: &str = "printer failure: ";

const SPEC_ATTRS: &[&str] = &["requires", "ensures", "variant"];
const SPEC_MACROS: &[&str] = &[
    "invariant",
    "partial_invariant",
    "proof_assert",
    "assume",
    "ghost",
    "use_lemma",
];
const SPEC_FNS: &[&str] = &["predicate", "logic"];
const BLOCK_CONTRACT: &str = "block_contract";

/// A formatted file and the regions kept as written.
pub struct Formatted {
    pub text: String,
    pub kept: Vec<Kept>,
}

/// A region kept as written: the line it starts on (from 1) and why.
pub struct Kept {
    pub line: usize,
    pub reason: String,
}

/// Formats the specifications of the Rust source `src`. Fails where `src` does not parse. A
/// byte order mark is kept, and a file whose every line ends in CRLF keeps its line ends; in a
/// file with both line ends, a formatted region's own lines end in LF.
pub fn format_source(src: &str, debug_check: bool) -> Result<Formatted, String> {
    let (bom, body) = match src.strip_prefix('\u{feff}') {
        Some(body) => ("\u{feff}", body),
        None => ("", src),
    };
    let crlf = body.contains("\r\n") && body.matches('\n').count() == body.matches("\r\n").count();
    let mut formatted = match crlf {
        true => format_lf(&body.replace("\r\n", "\n"), debug_check)?,
        false => format_lf(body, debug_check)?,
    };
    if crlf {
        formatted.text = formatted.text.replace('\n', "\r\n");
    }
    formatted.text.insert_str(0, bom);
    Ok(formatted)
}

fn format_lf(src: &str, debug_check: bool) -> Result<Formatted, String> {
    let mut text = src.to_owned();
    for _ in 0..MAX_PASSES {
        let (next, kept) = format_pass(&text, debug_check)?;
        if next == text {
            return Ok(Formatted { text, kept });
        }
        text = next;
    }
    Err(format!("the layout did not settle in {MAX_PASSES} passes"))
}

fn format_pass(src: &str, debug_check: bool) -> Result<(String, Vec<Kept>), String> {
    let file = syn::parse_file(src).map_err(|e| {
        let at = e.span().start();
        format!("{}:{}: {e}", at.line, at.column + 1)
    })?;
    let lines = LineIndex::new(src);
    let mut finder = RegionFinder::new(&lines, &file);
    finder.visit_file(&file);
    let regions = outermost(finder.regions);

    let mut out = src.to_owned();
    let mut kept = vec![];
    for region in regions.iter().rev() {
        match format_region(src, region, debug_check) {
            Ok(Some(inner)) => out.replace_range(region.open + 1..region.close, &inner),
            Ok(None) => {}
            Err(reason) => kept.push(Kept {
                line: lines.line_of(region.open),
                reason,
            }),
        }
    }
    kept.reverse();
    Ok((out, kept))
}

/// What a region's delimiters enclose.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// Comma-separated formulas in parentheses.
    Args,
    /// A function body in braces that is one formula.
    Body,
}

/// A region: the byte offsets of its opening and closing delimiters.
#[derive(Clone, Copy, Debug)]
struct Region {
    open: usize,
    close: usize,
    kind: Kind,
}

/// The regions that no other region encloses, in order.
fn outermost(mut regions: Vec<Region>) -> Vec<Region> {
    regions.sort_by_key(|r| (r.open, std::cmp::Reverse(r.close)));
    let mut out: Vec<Region> = vec![];
    for region in regions {
        if out.last().is_some_and(|last| region.close <= last.close) {
            continue;
        }
        out.push(region);
    }
    out
}

fn format_region(src: &str, region: &Region, debug_check: bool) -> Result<Option<String>, String> {
    let inner = &src[region.open + 1..region.close];
    if inner.contains([GROUP_OPEN_CHAR, GROUP_CLOSE_CHAR]) {
        return Err("it holds a character the printer marks its parentheses with".to_owned());
    }
    if inner.contains(">>=") {
        return Err("it holds `>>=`, which stands for `==>` while formatting".to_owned());
    }
    let line_start = src[..region.open].rfind('\n').map_or(0, |i| i + 1);
    let line_end = src[region.close..]
        .find('\n')
        .map_or(src.len(), |i| region.close + i);
    let prefix = &src[line_start..region.open];
    // What follows the closing delimiter and stays on its line (`)]`, `);`, `),`) counts for the
    // width; what follows that is not the region's to lay out.
    let rest = &src[region.close + 1..line_end];
    let suffix = &rest[..rest.len() - rest.trim_start_matches([')', ']', '}', ';', ',']).len()];
    let indent = prefix.len() - prefix.trim_start_matches(' ').len();
    if prefix[indent..].starts_with('\t') {
        return Err("it is indented by tabs".to_owned());
    }

    let printer = print::Printer::new(inner, comments::of(inner)?);
    let stand_in = inner.replace("==>", ">>=");
    let (open, close) = match region.kind {
        Kind::Args => ("(", ")"),
        Kind::Body => ("{", "}"),
    };
    let doc = match region.kind {
        Kind::Args => printer.region_args(&stand_in, suffix)?,
        Kind::Body => printer.region_body(&stand_in, suffix)?,
    };
    if !printer.placed_every_comment() {
        return Err("a comment stands where no line starts".to_owned());
    }
    let rendered =
        print::render(pretty::RcDoc::text(prefix.to_owned()).append(doc.nest(indent as isize)));
    let formatted = rendered
        .strip_prefix(prefix)
        .and_then(|r| r.strip_prefix(open))
        .and_then(|r| r.strip_suffix(suffix))
        .and_then(|r| r.strip_suffix(close))
        .ok_or_else(|| format!("{PRINTER_FAILED}it changed the text around the region"))?;
    if debug_check {
        check_formatting(inner, formatted, region.kind)?;
    }
    // The parentheses the printer adds shift the token indexes, so they are left out here.
    let (ungrouped, _) = split_markers(formatted)?;
    if comments::by_token_index(&ungrouped) != comments::by_token_index(inner) {
        return Err(format!("{PRINTER_FAILED}it moved a comment"));
    }
    let formatted = formatted
        .replace(GROUP_OPEN_CHAR, "(")
        .replace(GROUP_CLOSE_CHAR, ")");
    let lines_change = formatted.matches('\n').count() != inner.matches('\n').count();
    if lines_change && annotation_counts_lines_of(src, line_start, line_end) {
        return Err("a `//~` annotation of the ui tests counts the region's lines".to_owned());
    }
    Ok((formatted != inner).then_some(formatted))
}

/// Whether a `//~` annotation of the ui tests stands outside the region but is read against its
/// lines: on a line of the region (after its closing delimiter or before its opening one), or on
/// the own-line `//~^` comments right after it. Laying the region out in another number of lines
/// would move the annotation off the line its diagnostic is on.
fn annotation_counts_lines_of(src: &str, line_start: usize, line_end: usize) -> bool {
    if src[line_start..line_end].contains("//~") {
        return true;
    }
    src[line_end..]
        .lines()
        .skip(1)
        .take_while(|line| line.trim_start().starts_with("//"))
        .any(|line| line.trim_start().starts_with("//~"))
}

/// The checks `--debug-check` runs on a formatted region `formatted`, in which the printer marks
/// the parentheses it adds (see `GROUP_OPEN`): its tokens are those of `inner` and every added
/// parenthesis groups an operand.
fn check_formatting(inner: &str, formatted: &str, kind: Kind) -> Result<(), String> {
    let (ungrouped, marked) = split_markers(formatted)?;
    if token_texts(&ungrouped) != token_texts(inner) {
        return Err(format!("{CHECK_FAILED}formatting would change its tokens"));
    }
    if !grouping_is_sound(&ungrouped, &marked, kind) {
        return Err(format!(
            "{CHECK_FAILED}the parentheses it would add do not group an operand"
        ));
    }
    Ok(())
}

/// `text` without the printer's grouping markers, and the byte ranges between the markers of
/// each pair; `Err` where the markers are not balanced.
fn split_markers(text: &str) -> Result<(String, Vec<(usize, usize)>), String> {
    let mut plain = String::new();
    let mut open = vec![];
    let mut pairs = vec![];
    for c in text.chars() {
        match c {
            GROUP_OPEN_CHAR => open.push(plain.len()),
            GROUP_CLOSE_CHAR => {
                let start = open
                    .pop()
                    .ok_or_else(|| format!("{CHECK_FAILED}the grouping markers are unbalanced"))?;
                pairs.push((start, plain.len()));
            }
            _ => plain.push(c),
        }
    }
    match open.is_empty() {
        true => Ok((plain, pairs)),
        false => Err(format!("{CHECK_FAILED}the grouping markers are unbalanced")),
    }
}

/// Whether every range of `marked` in `plain`, the formatted text of a region of `kind` without
/// markers, is exactly an operand (spaces apart) that is a chain of an operator binding tighter
/// than the operator it is an operand of: the only place grouping parentheses may be added.
fn grouping_is_sound(plain: &str, marked: &[(usize, usize)], kind: Kind) -> bool {
    use syn::parse::Parser as _;
    struct Operands<'a> {
        lines: &'a LineIndex<'a>,
        grouped: Vec<(usize, usize)>,
    }
    impl<'ast> Visit<'ast> for Operands<'_> {
        fn visit_expr_binary(&mut self, binary: &'ast syn::ExprBinary) {
            for operand in [&*binary.left, &*binary.right] {
                let tighter = matches!(operand, syn::Expr::Binary(b)
                    if print::binds_tighter(&b.op, &binary.op));
                if tighter {
                    let span = syn::spanned::Spanned::span(operand);
                    self.grouped.push((
                        self.lines.offset(span.start()),
                        self.lines.offset(span.end()),
                    ));
                }
            }
            syn::visit::visit_expr_binary(self, binary);
        }
    }
    let stand_in = plain.replace("==>", ">>=");
    let lines = LineIndex::new(&stand_in);
    let mut operands = Operands {
        lines: &lines,
        grouped: vec![],
    };
    match kind {
        Kind::Args => {
            let Ok(args) =
                syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
                    .parse_str(&stand_in)
            else {
                return false;
            };
            args.iter().for_each(|e| operands.visit_expr(e));
        }
        Kind::Body => {
            let Ok(body) = syn::parse_str::<syn::Expr>(&stand_in) else {
                return false;
            };
            operands.visit_expr(&body);
        }
    }
    marked.iter().all(|&(start, end)| {
        let text = &plain[start..end];
        let start = start + (text.len() - text.trim_start().len());
        let end = end - (text.len() - text.trim_end().len());
        operands.grouped.contains(&(start, end))
    })
}

/// The operators of more than one character. proc-macro2 gives them as single-character puncts,
/// each but the last joint to the next, so they are glued back here: `==` and `= =` differ, while
/// a punct that only happens to stand next to another (`Vec<T>|`, laid out on two lines) does not.
const GLUED: &[&str] = &[
    "==", "!=", "<=", ">=", "&&", "||", "->", "=>", "::", "..", "..=", "...", "<<", ">>", "+=",
    "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<=", ">>=",
];

/// The tokens of `text` as written, delimiters included, multi-character operators as one
/// token; `None` where it does not lex.
fn token_texts(text: &str) -> Option<Vec<String>> {
    fn flatten(stream: TokenStream, out: &mut Vec<String>) {
        let mut joint_before = false;
        for tt in stream {
            let TokenTree::Punct(punct) = tt else {
                joint_before = false;
                flatten_other(tt, out);
                continue;
            };
            let c = punct.as_char();
            let glued = joint_before
                && out
                    .last()
                    .is_some_and(|last| GLUED.contains(&format!("{last}{c}").as_str()));
            match out.last_mut() {
                Some(last) if glued => last.push(c),
                _ => out.push(c.to_string()),
            }
            joint_before = punct.spacing() == Spacing::Joint;
        }
    }
    fn flatten_other(tt: TokenTree, out: &mut Vec<String>) {
        match tt {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    proc_macro2::Delimiter::Parenthesis => ("(", ")"),
                    proc_macro2::Delimiter::Brace => ("{", "}"),
                    proc_macro2::Delimiter::Bracket => ("[", "]"),
                    proc_macro2::Delimiter::None => ("", ""),
                };
                out.push(open.to_owned());
                flatten(group.stream(), out);
                out.push(close.to_owned());
            }
            TokenTree::Ident(ident) => out.push(ident.to_string()),
            TokenTree::Literal(lit) => out.push(lit.to_string()),
            // `flatten` takes the puncts.
            TokenTree::Punct(punct) => out.push(punct.as_char().to_string()),
        }
    }
    let stream: TokenStream = text.parse().ok()?;
    let mut out = vec![];
    flatten(stream, &mut out);
    Some(out)
}

/// Byte offsets of the lines of a text, to read proc-macro2's line and column positions.
pub(crate) struct LineIndex<'a> {
    text: &'a str,
    starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    pub(crate) fn new(text: &'a str) -> Self {
        let starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        LineIndex { text, starts }
    }

    /// The byte offset of `at`, whose column counts characters.
    pub(crate) fn offset(&self, at: LineColumn) -> usize {
        let start = self.starts[at.line - 1];
        self.text[start..]
            .char_indices()
            .nth(at.column)
            .map_or(self.text.len(), |(i, _)| start + i)
    }

    fn line_of(&self, offset: usize) -> usize {
        self.starts.partition_point(|&start| start <= offset)
    }
}

/// The names of `thrust_macros` a file imports.
enum Imported {
    All,
    Names(Vec<String>),
}

impl Imported {
    fn of(file: &syn::File) -> Self {
        struct Uses(Vec<String>, bool);
        impl<'ast> Visit<'ast> for Uses {
            fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
                if let syn::UseTree::Path(path) = &item.tree {
                    if path.ident == "thrust_macros" {
                        self.collect(&path.tree);
                    }
                }
            }
        }
        impl Uses {
            fn collect(&mut self, tree: &syn::UseTree) {
                match tree {
                    syn::UseTree::Name(name) => self.0.push(name.ident.to_string()),
                    syn::UseTree::Group(group) => group.items.iter().for_each(|t| self.collect(t)),
                    syn::UseTree::Glob(_) => self.1 = true,
                    syn::UseTree::Path(_) | syn::UseTree::Rename(_) => {}
                }
            }
        }
        let mut uses = Uses(vec![], false);
        uses.visit_file(file);
        match uses {
            Uses(_, true) => Imported::All,
            Uses(names, false) => Imported::Names(names),
        }
    }

    fn contains(&self, name: &str) -> bool {
        match self {
            Imported::All => true,
            Imported::Names(names) => names.iter().any(|n| n == name),
        }
    }
}

struct RegionFinder<'a> {
    lines: &'a LineIndex<'a>,
    imported: Imported,
    regions: Vec<Region>,
}

impl<'a> RegionFinder<'a> {
    fn new(lines: &'a LineIndex<'a>, file: &syn::File) -> Self {
        RegionFinder {
            lines,
            imported: Imported::of(file),
            regions: vec![],
        }
    }

    /// Whether `path` names one of `names` of `thrust_macros`.
    fn names(&self, path: &syn::Path, names: &[&str]) -> bool {
        let segments: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        match &segments[..] {
            [krate, name] => krate == "thrust_macros" && names.contains(&name.as_str()),
            [name] => {
                path.leading_colon.is_none()
                    && names.contains(&name.as_str())
                    && self.imported.contains(name)
            }
            _ => false,
        }
    }

    fn push(&mut self, span: proc_macro2::extra::DelimSpan, kind: Kind) {
        self.regions.push(Region {
            open: self.lines.offset(span.open().start()),
            close: self.lines.offset(span.close().start()),
            kind,
        });
    }

    fn spec_fn(&mut self, attrs: &[syn::Attribute], block: Option<&syn::Block>) {
        if !attrs.iter().any(|a| self.names(a.path(), SPEC_FNS)) {
            return;
        }
        let Some(block) = block else {
            return;
        };
        if let [syn::Stmt::Expr(_, None)] = &block.stmts[..] {
            self.push(block.brace_token.span, Kind::Body);
        }
    }

    /// The `requires(..)` and `ensures(..)` among the arguments of a `block_contract!`.
    fn block_contract(&mut self, tokens: &TokenStream) {
        let tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
        for pair in tokens.windows(2) {
            let [TokenTree::Ident(ident), TokenTree::Group(group)] = pair else {
                continue;
            };
            let contract = ident == "requires" || ident == "ensures";
            if contract && group.delimiter() == proc_macro2::Delimiter::Parenthesis {
                self.push(group.delim_span(), Kind::Args);
            }
        }
    }
}

impl<'ast> Visit<'ast> for RegionFinder<'_> {
    fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
        if let syn::Meta::List(list) = &attr.meta {
            if let syn::MacroDelimiter::Paren(paren) = &list.delimiter {
                if self.names(&list.path, SPEC_ATTRS) {
                    self.push(paren.span, Kind::Args);
                }
            }
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let syn::MacroDelimiter::Paren(paren) = &mac.delimiter else {
            return;
        };
        if self.names(&mac.path, SPEC_MACROS) {
            self.push(paren.span, Kind::Args);
        } else if self.names(&mac.path, &[BLOCK_CONTRACT]) {
            self.block_contract(&mac.tokens);
        }
    }

    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        self.spec_fn(&item.attrs, Some(&item.block));
        syn::visit::visit_item_fn(self, item);
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        self.spec_fn(&item.attrs, Some(&item.block));
        syn::visit::visit_impl_item_fn(self, item);
    }

    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        self.spec_fn(&item.attrs, item.default.as_ref());
        syn::visit::visit_trait_item_fn(self, item);
    }
}

#[cfg(test)]
mod tests;
