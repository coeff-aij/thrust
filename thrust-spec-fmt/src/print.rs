//! The layout of a formula, as a Wadler-style document of the `pretty` crate, as verusfmt lays
//! out Verus syntax. A group is printed on one line where it fits in [`crate::WIDTH`] and is
//! broken otherwise:
//!
//! - a chain of the connectives (`&&`, `||`, `==>`) or of comparisons puts each operator at the
//!   head of a line, one operand per line (each conjunct is one fact). The operators of `&&`, `||` and
//!   `==>` stand flush with the first operand; those of the comparisons are indented by four;
//! - a chain of arithmetic, bit or shift operators (`+ -`, `* / %`, `&`, `|`, `^`, `<< >>`; `+`
//!   and `-` are one chain, as are `* / %`) is filled: where it breaks, consecutive operands
//!   that fit on a line go together on it, and an operand starts a line, with its operator at
//!   its head and indented by four, only where it does not fit after the one before. An operand
//!   that itself breaks occupies its own lines, and the next operand starts a line. Rejected:
//!   one operand per line, which printed one `requires` of the case study in 23 lines, and
//!   filling the connectives, which would put several facts on a line;
//! - a chain of arithmetic, bit or shift operators whose last operand is bracketed (a
//!   parenthesised chain, a call or a method call) and whose other operands, with the opening
//!   bracket, fit on the line it starts on keeps them there and breaks inside the brackets,
//!   as rustfmt overflows a last argument (`3 * (` and the operands inside the parentheses on
//!   the lines after it), unless the last operand fits on a line of its own. An operand that
//!   binds tighter counts as parenthesised here, as formatting the result again reads the
//!   parentheses it adds. Such a chain is not a broken chain for the next rule, so it gets no
//!   added parentheses. Rejected: the overflow
//!   for the connectives and the comparisons, whose operands stay one per line; and the
//!   overflow where the last operand fits on its own line, which broke the brackets of a call
//!   that fits (`a + f(` and a lone argument);
//! - an operand that is a chain of an operator binding tighter than its parent's and does not fit
//!   on a line is wrapped in parentheses so that its grouping shows; parentheses the source has
//!   around a chain, as an operand or under `!`, are used in the
//!   same way and never removed, so a formula formatted once keeps the parentheses it was given.
//!   The parentheses hug their content: `(` stands on the line of the first token of the chain
//!   and `)` after its last token, and the lines between are indented by four. Rejected:
//!   parentheses on lines of their own, which cost two lines per group, and dropping the added
//!   parentheses, which hides the grouping the token check relies on;
//! - brackets that open on one line share one indent, as in rustfmt: the lines after the first
//!   of a chain, of a hugged parenthesis and of the parenthesised last operand of an overflowing
//!   chain are indented by four from the line the first bracket stands on (`&& ((3 * (` and then
//!   the operands, `+ pow2(qa)` and `< b` at that indent), and the closing bracket of an
//!   overflowing operand goes back to that line's indent. Only the first operand of a chain starts
//!   on the head line; the others start lines of their own and indent anew. Rejected: one indent
//!   per bracket, which put the operands 16 columns right of the line that opened them;
//! - the groups of a chain break loosest first: `a && b ==> c` breaks before `==>` and keeps
//!   `a && b` on a line while that fits;
//! - two adjacent conjuncts that bound one operand (`0 <= x && x < n`) are one unit of a `&&`
//!   chain and never separated;
//! - the arguments of a call, of a region, and the parameters of a closure go one per line,
//!   indented by four, with the closing delimiter on a line of its own;
//! - a call whose only argument is a closure (`forall(|x: Int| ..)`) keeps the closure's header
//!   on its line and breaks before the body;
//! - a block of one expression and an `if` with its `else if` and `else` branches go on one line
//!   where they fit, and otherwise each branch goes on lines of its own, indented by four (an
//!   `else if` chain breaks as a whole);
//! - a region whose only argument is a closure, or a call whose only argument is a closure, is
//!   hugged by the region's parentheses: `ensures(forall(|x: Int|` stays on one line and the
//!   body breaks below it;
//! - a call with a closure that has a return type, as its only argument, does not overflow: it
//!   is laid out as any other operand;
//! - paths, literals, types, patterns, struct literals and macro calls (`old!(x)`) are printed as
//!   written, and must be on one line;
//! - a run of `//` comments on lines of their own is printed on lines of its own before the token
//!   it stands before, at that token's indent, where a line starts there in the broken layout:
//!   before the operator of a connective or a comparison, an argument of a call or a region, a
//!   function body, the expression of a block and a closure's expression body. A comment between
//!   two bounds of one operand keeps them apart. Each comment line breaks every group around
//!   it. Rejected: placing a comment elsewhere, such as inside an arithmetic chain that is
//!   filled, where it would have to move past tokens.
//!
//! The printer reads a formula parsed from the region's text with `==>` replaced by `>>=`, and
//! prints every token from the original text, so `==>` comes back as written.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use pretty::RcDoc;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{BinOp, Expr};

use crate::comments::Comments;
use crate::{LineIndex, GROUP_CLOSE, GROUP_OPEN};

type Doc = RcDoc<'static, ()>;

/// Why a region is kept as written.
type Unsupported = String;

pub(crate) fn render(doc: Doc) -> String {
    let mut out = String::new();
    doc.render_fmt(crate::WIDTH, &mut out)
        .expect("writing to a String does not fail");
    out
}

type ChainMemo = HashMap<(*const syn::ExprBinary, bool), Result<Chain, Unsupported>>;

pub(crate) struct Printer<'a> {
    lines: LineIndex<'a>,
    /// The layout of each chain, by its node's address and `indent_set_by_head`: a chain asks
    /// for the layout of its last operand again to try the overflow, and without this the layouts
    /// of a nest of brackets would be computed once per way to reach them, which is exponential
    /// in the depth. A printer serves one region, whose syntax tree stays where it is meanwhile,
    /// so the addresses are valid keys.
    chains: RefCell<ChainMemo>,
    comments: Comments,
    /// The offsets of the tokens whose comments a layout has printed.
    placed: RefCell<HashSet<usize>>,
}

impl<'a> Printer<'a> {
    /// A printer of formulas whose tokens are read from `text`, which has `comments`.
    pub(crate) fn new(text: &'a str, comments: Comments) -> Self {
        Printer {
            lines: LineIndex::new(text),
            chains: RefCell::default(),
            comments,
            placed: RefCell::default(),
        }
    }

    /// Whether every comment run is printed by the layouts made so far.
    pub(crate) fn placed_every_comment(&self) -> bool {
        self.placed.borrow().len() == self.comments.len()
    }

    fn has_comments_before(&self, node: &impl Spanned) -> bool {
        let offset = self.lines.offset(node.span().start());
        self.comments.contains_key(&offset)
    }

    /// The comment lines that stand before `node`, each followed by a line break.
    fn comments_before(&self, node: &impl Spanned) -> Doc {
        let offset = self.lines.offset(node.span().start());
        let Some(run) = self.comments.get(&offset) else {
            return RcDoc::nil();
        };
        self.placed.borrow_mut().insert(offset);
        run.iter().fold(RcDoc::nil(), |doc, line| {
            doc.append(RcDoc::text(line.clone()))
                .append(RcDoc::hardline())
        })
    }

    /// `expr` after the comments that stand before it.
    fn commented(&self, expr: &Expr) -> Result<Doc, Unsupported> {
        Ok(self.comments_before(expr).append(self.expr(expr)?))
    }

    /// `(args)suffix` of a region whose text, with `==>` stood in for, is `stand_in`.
    pub(crate) fn region_args(&self, stand_in: &str, suffix: &str) -> Result<Doc, Unsupported> {
        use syn::parse::Parser as _;
        let args = Punctuated::<Expr, syn::Token![,]>::parse_terminated
            .parse_str(stand_in)
            .map_err(|e| format!("it does not parse: {e}"))?;
        if args.trailing_punct() {
            return Err("it ends with a comma".to_owned());
        }
        if let [arg] = args.iter().collect::<Vec<_>>()[..] {
            if ends_in_closure(arg) && !self.has_comments_before(arg) {
                return Ok(RcDoc::text("(")
                    .append(self.expr(arg)?)
                    .append(")")
                    .append(RcDoc::text(suffix.to_owned())));
            }
        }
        let args = args
            .iter()
            .map(|e| self.commented(e))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(list("(", args, ")")
            .append(RcDoc::text(suffix.to_owned()))
            .group())
    }

    /// `{ body }suffix` of a function body that is one formula.
    pub(crate) fn region_body(&self, stand_in: &str, suffix: &str) -> Result<Doc, Unsupported> {
        let body: Expr = syn::parse_str(stand_in).map_err(|e| format!("it does not parse: {e}"))?;
        Ok(RcDoc::text("{")
            .append(RcDoc::hardline().append(self.commented(&body)?).nest(4))
            .append(RcDoc::hardline())
            .append("}")
            .append(RcDoc::text(suffix.to_owned())))
    }

    /// The text between `before` and `after` as written, such as the ` .` of `x.0 .1`, where
    /// `x.0.1` would lex `0.1` as one literal.
    fn between(&self, before: &impl Spanned, after: &impl Spanned) -> Result<Doc, Unsupported> {
        let start = self.lines.offset(before.span().end());
        let end = self.lines.offset(after.span().start());
        let text = &self.lines.text[start..end];
        if text.contains('\n') {
            return Err("a field access spans several lines".to_owned());
        }
        Ok(RcDoc::text(text.to_owned()))
    }

    /// `node` as written, which must be on one line.
    fn leaf(&self, node: &impl Spanned) -> Result<Doc, Unsupported> {
        Ok(RcDoc::text(self.text_of(node)?))
    }

    /// The text of `node` as written, which must be on one line.
    fn text_of(&self, node: &impl Spanned) -> Result<String, Unsupported> {
        let span = node.span();
        let start = self.lines.offset(span.start());
        let end = self.lines.offset(span.end());
        let text = &self.lines.text[start..end];
        if text.contains('\n') {
            return Err(format!("`{}` spans several lines", self.head(node)));
        }
        Ok(text.to_owned())
    }

    fn expr(&self, expr: &Expr) -> Result<Doc, Unsupported> {
        self.expr_at(expr, false)
    }

    /// `expr`, which starts on the head line of a block whose continuation indent is already
    /// set (`indent_set_by_head`, see [`Self::layout`]) or not.
    fn expr_at(&self, expr: &Expr, indent_set_by_head: bool) -> Result<Doc, Unsupported> {
        if has_attrs(expr) {
            return Err("an expression has an attribute".to_owned());
        }
        match expr {
            Expr::Binary(binary) => self.chain(binary, indent_set_by_head),
            Expr::Unary(unary) => Ok(self
                .leaf(&unary.op)?
                .append(self.gap(&unary.op, &unary.expr))
                .append(self.expr_at(&unary.expr, indent_set_by_head)?)),
            Expr::Paren(paren) => match &*paren.expr {
                Expr::Binary(binary) if binary.attrs.is_empty() => {
                    self.grouped(binary, true, indent_set_by_head)
                }
                inner => Ok(RcDoc::text("(").append(self.expr(inner)?).append(")")),
            },
            Expr::Group(group) => self.expr_at(&group.expr, indent_set_by_head),
            Expr::Call(call) => Ok(self
                .expr_at(&call.func, indent_set_by_head)?
                .append(self.args(&call.args)?)),
            Expr::MethodCall(call) => {
                let mut doc = self
                    .expr_at(&call.receiver, indent_set_by_head)?
                    .append(".")
                    .append(self.leaf(&call.method)?);
                if let Some(turbofish) = &call.turbofish {
                    doc = doc.append(self.leaf(turbofish)?);
                }
                Ok(doc.append(self.args(&call.args)?))
            }
            Expr::Field(field) => Ok(self
                .expr_at(&field.base, indent_set_by_head)?
                .append(self.between(&field.base, &field.member)?)
                .append(self.leaf(&field.member)?)),
            Expr::Index(index) => Ok(self
                .expr_at(&index.expr, indent_set_by_head)?
                .append("[")
                .append(self.expr(&index.index)?)
                .append("]")),
            Expr::Reference(reference) => {
                let (mutability, gap) = match reference.mutability {
                    Some(_) => ("&mut ", ""),
                    None => ("&", self.gap(&reference.and_token, &reference.expr)),
                };
                Ok(RcDoc::text(mutability)
                    .append(gap)
                    .append(self.expr_at(&reference.expr, indent_set_by_head)?))
            }
            Expr::Cast(cast) => Ok(self
                .expr_at(&cast.expr, indent_set_by_head)?
                .append(" as ")
                .append(self.leaf(&cast.ty)?)),
            Expr::Closure(closure) => self.closure(closure),
            Expr::Tuple(tuple) if tuple.elems.trailing_punct() => {
                Err("a tuple ends with a comma".to_owned())
            }
            Expr::Tuple(tuple) => {
                let elems = tuple
                    .elems
                    .iter()
                    .map(|e| self.expr(e))
                    .collect::<Result<_, _>>()?;
                Ok(list("(", elems, ")").group())
            }
            Expr::Block(block) => self.block(block),
            Expr::If(expr_if) => self.expr_if(expr_if),
            Expr::Lit(_) | Expr::Path(_) | Expr::Macro(_) | Expr::Struct(_) => self.leaf(expr),
            Expr::Array(_)
            | Expr::Assign(_)
            | Expr::Async(_)
            | Expr::Await(_)
            | Expr::Break(_)
            | Expr::Const(_)
            | Expr::Continue(_)
            | Expr::ForLoop(_)
            | Expr::Infer(_)
            | Expr::Let(_)
            | Expr::Loop(_)
            | Expr::Match(_)
            | Expr::Range(_)
            | Expr::RawAddr(_)
            | Expr::Repeat(_)
            | Expr::Return(_)
            | Expr::Try(_)
            | Expr::TryBlock(_)
            | Expr::Unsafe(_)
            | Expr::Verbatim(_)
            | Expr::While(_)
            | Expr::Yield(_) => Err(format!(
                "the printer does not lay out `{}`",
                self.head(expr)
            )),
            // syn's `Expr` is `non_exhaustive`: a form a later syn adds is kept as written too.
            _ => Err(format!(
                "the printer does not lay out `{}`",
                self.head(expr)
            )),
        }
    }

    /// The space between the prefix operator `op` and its `operand` where the source has
    /// whitespace there and both sides are operator characters (`& &y`, `- -z`): written together
    /// they would be other tokens (`&&`) or a different spelling; nothing otherwise.
    fn gap(&self, op: &impl Spanned, operand: &impl Spanned) -> &'static str {
        let start = self.lines.offset(op.span().end());
        let end = self.lines.offset(operand.span().start());
        let text = self.lines.text;
        let apart = text
            .get(start..end)
            .is_some_and(|between| !between.is_empty());
        let is_operator = |c: char| c.is_ascii_punctuation() && !"()[]{}_".contains(c);
        let adjacent = text[..start].chars().next_back().is_some_and(is_operator)
            && text[end..].chars().next().is_some_and(is_operator);
        match apart && adjacent {
            true => " ",
            false => "",
        }
    }

    /// A chain of one operator level: `==>` (stood in by `>>=`) nests to the right, every other
    /// operator to the left.
    fn chain(
        &self,
        binary: &syn::ExprBinary,
        indent_set_by_head: bool,
    ) -> Result<Doc, Unsupported> {
        let chain = self.layout(binary, indent_set_by_head)?;
        Ok(chain
            .choose(
                chain.lines.clone(),
                Setting::bare(),
                continuation(indent_set_by_head),
            )
            .group())
    }

    /// The layouts of a chain and its number of units. A unit is an operand, or two conjuncts
    /// that bound one operand.
    ///
    /// The lines after the first are indented by four from the line the chain starts on. The
    /// brackets that open on that line (`((3 * (`) share that one indent: where `indent_set_by_head` is
    /// set, the chain starts on the head line of a block that has set it, and indents its lines by
    /// nothing more. Only the first operand starts on the head line; the others start lines of
    /// their own.
    fn layout(
        &self,
        binary: &syn::ExprBinary,
        indent_set_by_head: bool,
    ) -> Result<Chain, Unsupported> {
        let key = (binary as *const syn::ExprBinary, indent_set_by_head);
        if let Some(done) = self.chains.borrow().get(&key) {
            return done.clone();
        }
        let chain = self.lay_out_chain(binary, indent_set_by_head);
        self.chains.borrow_mut().insert(key, chain.clone());
        chain
    }

    fn lay_out_chain(
        &self,
        binary: &syn::ExprBinary,
        indent_set_by_head: bool,
    ) -> Result<Chain, Unsupported> {
        if precedence(&binary.op).is_none() {
            return Err("the printer does not know an operator".to_owned());
        }
        let mut operands = vec![];
        let mut ops = vec![];
        flatten(binary, &binary.op, &mut operands, &mut ops);
        let mut units = vec![];
        let mut i = 0;
        while i < operands.len() {
            let start = i;
            // A comment between two bounds keeps them apart, where it stands.
            let pair = matches!(binary.op, BinOp::And(_))
                && i + 1 < operands.len()
                && self.bound_pair(operands[i], operands[i + 1])
                && !self.has_comments_before(ops[i]);
            let doc = if pair {
                i += 2;
                self.expr_at(operands[start], indent_set_by_head && start == 0)?
                    .append(" ")
                    .append(self.leaf(ops[start])?)
                    .append(" ")
                    .append(self.expr(operands[start + 1])?)
            } else {
                i += 1;
                self.operand(
                    &binary.op,
                    operands[start],
                    indent_set_by_head && start == 0,
                )?
            };
            // The operator before a unit is the one before its first operand, and so are the
            // comments before it.
            let (op, comments) = match start {
                0 => (None, RcDoc::nil()),
                _ => (
                    Some(self.text_of(ops[start - 1])?),
                    self.comments_before(ops[start - 1]),
                ),
            };
            let width = flat_width(&doc);
            units.push(Unit {
                op,
                comments,
                doc,
                width,
            });
        }
        let count = units.len();
        if is_fill(&binary.op) && ops.iter().any(|op| self.has_comments_before(*op)) {
            return Err("a comment stands in a chain of arithmetic or bit operators".to_owned());
        }
        if !is_fill(&binary.op) {
            return Ok(Chain {
                lines: one_per_line(units, is_logical(&binary.op), indent_set_by_head),
                units: count,
                overflow: None,
            });
        }
        let last = operands[operands.len() - 1];
        let overflow = self.overflow(&binary.op, &units, last, indent_set_by_head)?;
        Ok(Chain {
            lines: fill(units, indent_set_by_head),
            units: count,
            overflow,
        })
    }

    /// The layout of a chain of `units` whose last operand is `last`, where the operands before
    /// it stay on the head line and the break is inside the brackets of `last`; `None` where
    /// `last` is not bracketed.
    fn overflow(
        &self,
        parent: &BinOp,
        units: &[Unit],
        last: &Expr,
        indent_set_by_head: bool,
    ) -> Result<Option<Overflow>, Unsupported> {
        let Some(Bracketed {
            doc: tail,
            open_width,
            added_width,
        }) = self.bracketed(parent, last, indent_set_by_head)?
        else {
            return Ok(None);
        };
        let (head, before_last) = units.split_first().expect("a chain has an operand");
        let before_last = &before_last[..before_last.len() - 1];
        let mut width = head.width + open_width;
        let mut rest = RcDoc::nil();
        for unit in before_last {
            let op = unit
                .op
                .clone()
                .expect("a unit after the first has an operator");
            width += op.len() + 2 + unit.width;
            rest = rest.append(format!(" {op} ")).append(unit.doc.clone());
        }
        let op = units[units.len() - 1]
            .op
            .clone()
            .expect("an operator before the last");
        width += op.len() + 2;
        let last_width = op.len() + 1 + flat_width(&tail) + added_width;
        rest = rest.append(format!(" {op} ")).append(tail);
        Ok(Some(Overflow {
            head_width: width,
            last_width,
            doc: head.doc.clone().append(rest),
        }))
    }

    /// `expr` as the last operand that holds the break of a chain: a parenthesised chain, a
    /// call or a method call, as a document that breaks inside its brackets, and the width of
    /// what stands before that break (up to the opening bracket, and a closure's parameters).
    fn bracketed(
        &self,
        parent: &BinOp,
        expr: &Expr,
        indent_set_by_head: bool,
    ) -> Result<Option<Bracketed>, Unsupported> {
        match expr {
            // A chain that binds tighter than `parent` is bracketed by the parentheses the
            // printer adds where it breaks, as formatting the result again will find it.
            Expr::Paren(_) | Expr::Binary(_) => match as_group(parent, expr) {
                Some((binary, written)) => Ok(Some(Bracketed {
                    doc: self.block_in_parentheses(binary, written, indent_set_by_head)?,
                    open_width: 1,
                    added_width: if written { 0 } else { 2 },
                })),
                None => Ok(None),
            },
            Expr::Call(call) => {
                let before = flat_width(&self.expr(&call.func)?) + 1;
                let Some(closure) = self.closure_head_width(&call.args)? else {
                    return Ok(None);
                };
                Ok(Some(Bracketed {
                    doc: self.overflow_call(self.expr(expr)?, indent_set_by_head),
                    open_width: before + closure,
                    added_width: 0,
                }))
            }
            Expr::MethodCall(call) => {
                let mut before = flat_width(&self.expr(&call.receiver)?) + 1;
                before += self.text_of(&call.method)?.len() + 1;
                if let Some(turbofish) = &call.turbofish {
                    before += self.text_of(turbofish)?.len();
                }
                let Some(closure) = self.closure_head_width(&call.args)? else {
                    return Ok(None);
                };
                Ok(Some(Bracketed {
                    doc: self.overflow_call(self.expr(expr)?, indent_set_by_head),
                    open_width: before + closure,
                    added_width: 0,
                }))
            }
            _ => Ok(None),
        }
    }

    /// A call that holds the break of a chain, whose brackets open on the head line: where the
    /// indent is set by the head (`indent_set_by_head`) its arguments stay at it and the closing
    /// bracket goes back by four.
    fn overflow_call(&self, call: Doc, indent_set_by_head: bool) -> Doc {
        match indent_set_by_head {
            true => call.nest(-4),
            false => call,
        }
    }

    /// The width of a sole closure argument up to where it breaks (its parameters, and the `{`
    /// of a block body); 0 for other arguments, `None` for a closure with a return type.
    fn closure_head_width(
        &self,
        args: &Punctuated<Expr, syn::Token![,]>,
    ) -> Result<Option<usize>, Unsupported> {
        let [Expr::Closure(closure)] = args.iter().collect::<Vec<_>>()[..] else {
            return Ok(Some(0));
        };
        if !matches!(closure.output, syn::ReturnType::Default) {
            return Ok(None);
        }
        let mut width = 2;
        for param in &closure.inputs {
            width += self.text_of(param)?.len();
        }
        width += 2 * closure.inputs.len().saturating_sub(1);
        if matches!(&*closure.body, Expr::Block(_)) {
            width += 2;
        }
        Ok(Some(width))
    }

    /// An operand of the operator `parent`: one that is a chain of an operator binding tighter
    /// lays out as a block of its own where it does not fit (see [`Self::grouped`]).
    fn operand(
        &self,
        parent: &BinOp,
        expr: &Expr,
        indent_set_by_head: bool,
    ) -> Result<Doc, Unsupported> {
        match as_group(parent, expr) {
            Some((binary, false)) => self.grouped(binary, false, indent_set_by_head),
            Some((_, true)) | None => self.expr_at(expr, indent_set_by_head),
        }
    }

    /// `binary` as a block where it does not fit: its lines indented by four, with `(` before
    /// the first and `)` after the last. The parentheses are the source's where `written`, and
    /// otherwise the printer's, which show only in the broken layout. A chain whose last
    /// operand is bracketed and whose head fits keeps the head on its line and breaks inside
    /// the brackets, and then needs no parentheses.
    fn grouped(
        &self,
        binary: &syn::ExprBinary,
        written: bool,
        indent_set_by_head: bool,
    ) -> Result<Doc, Unsupported> {
        let chain = self.layout(binary, true)?;
        let (open, close) = match written {
            true => (RcDoc::text("("), RcDoc::text(")")),
            false => (
                RcDoc::text(GROUP_OPEN).flat_alt(RcDoc::nil()),
                RcDoc::text(GROUP_CLOSE).flat_alt(RcDoc::nil()),
            ),
        };
        if chain.units == 1 {
            // One unit has no line to break at; only the written parentheses stay.
            return Ok(match written {
                true => RcDoc::text("(").append(chain.lines).append(")"),
                false => chain.lines,
            });
        }
        let block = open
            .append(
                chain
                    .lines
                    .clone()
                    .nest(continuation(indent_set_by_head) as isize),
            )
            .append(close);
        // The overflow layout is chosen as it will be where the printer's parentheses are written
        // ones, so that formatting the result again keeps it: the head counts the `(`.
        let overflow = Setting {
            open: if written {
                RcDoc::text("(")
            } else {
                RcDoc::nil()
            },
            close: if written {
                RcDoc::text(")")
            } else {
                RcDoc::nil()
            },
            before: 1,
            nest: continuation(indent_set_by_head),
        };
        Ok(chain
            .choose(block, overflow, continuation(indent_set_by_head))
            .group())
    }

    /// `(`, `binary` on lines indented by four, `)` on a line of its own, where it does not fit:
    /// the brackets of the last operand of a chain, which hold its break.
    fn block_in_parentheses(
        &self,
        binary: &syn::ExprBinary,
        written: bool,
        indent_set_by_head: bool,
    ) -> Result<Doc, Unsupported> {
        let chain = self.layout(binary, false)?;
        let lines = chain.choose(chain.lines.clone(), Setting::bare(), 4);
        // Where the head has set the indent (`indent_set_by_head`) the lines stay at it and `)`
        // goes back to the line's.
        let (inside, closing) = match indent_set_by_head {
            true => (0, -4),
            false => (4, 0),
        };
        let (open, close) = match written {
            true => (RcDoc::text("("), RcDoc::text(")")),
            false => (
                RcDoc::text(GROUP_OPEN).flat_alt(RcDoc::nil()),
                RcDoc::text(GROUP_CLOSE).flat_alt(RcDoc::nil()),
            ),
        };
        Ok(open
            .append(RcDoc::line_().append(lines).nest(inside))
            .append(RcDoc::line_().append(close).nest(closing))
            .group())
    }

    /// Whether two conjuncts bound one operand: each is `<`, `<=`, `>` or `>=`, and the greater
    /// side of one is the lesser side of the other, as `thrust::noncanonical_bounds` reads them
    /// (`0 <= x && x < n`, `x >= 0 && x <= n`), compared as text without spaces. Where it differs
    /// from the lint, it pairs more, because the layout is the same either way:
    /// - it does not ask that one bound be a constant, which needs types;
    /// - it reads through redundant parentheses (`0 <= y && (y) < n`);
    /// - it pairs cast operands (`(x as u8) < n`), which the lint leaves alone only because its
    ///   rewriting could not write them without parentheses.
    fn bound_pair(&self, first: &Expr, second: &Expr) -> bool {
        let (Some((a_less, a_greater)), Some((b_less, b_greater))) =
            (self.comparison(first), self.comparison(second))
        else {
            return false;
        };
        a_greater == b_less || b_greater == a_less
    }

    /// The text without spaces of the lesser and the greater side of an ordering comparison.
    fn comparison(&self, expr: &Expr) -> Option<(String, String)> {
        let Expr::Binary(b) = expr else {
            return None;
        };
        let (less, greater) = match b.op {
            BinOp::Lt(_) | BinOp::Le(_) => (&b.left, &b.right),
            BinOp::Gt(_) | BinOp::Ge(_) => (&b.right, &b.left),
            _ => return None,
        };
        let squash = |e: &Expr| -> String {
            let e = strip_parens(e);
            let start = self.lines.offset(e.span().start());
            let end = self.lines.offset(e.span().end());
            self.lines.text[start..end]
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect()
        };
        Some((squash(less), squash(greater)))
    }

    /// `{ e }` of a block that is one expression.
    fn block(&self, block: &syn::ExprBlock) -> Result<Doc, Unsupported> {
        if !block.attrs.is_empty() || block.label.is_some() {
            return Err("a block has an attribute or a label".to_owned());
        }
        Ok(self.braced(&block.block)?.group())
    }

    fn braced(&self, block: &syn::Block) -> Result<Doc, Unsupported> {
        let [syn::Stmt::Expr(expr, None)] = &block.stmts[..] else {
            return Err("a block is not one expression".to_owned());
        };
        Ok(RcDoc::text("{")
            .append(RcDoc::line().append(self.commented(expr)?).nest(4))
            .append(RcDoc::line())
            .append("}"))
    }

    /// `if c { a } else { b }`, on one line or with each branch on lines of its own; an
    /// `else if` chain breaks as a whole.
    fn expr_if(&self, expr_if: &syn::ExprIf) -> Result<Doc, Unsupported> {
        let mut doc = RcDoc::text("if ")
            .append(self.expr(&expr_if.cond)?)
            .append(" ")
            .append(self.braced(&expr_if.then_branch)?);
        if let Some((_, otherwise)) = &expr_if.else_branch {
            let otherwise = match &**otherwise {
                Expr::If(nested) if nested.attrs.is_empty() => self.expr_if(nested)?,
                Expr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
                    self.braced(&block.block)?
                }
                _ => return Err("an `else` is neither a block nor an `if`".to_owned()),
            };
            doc = doc.append(" else ").append(otherwise);
        }
        Ok(doc.group())
    }

    fn args(&self, args: &Punctuated<Expr, syn::Token![,]>) -> Result<Doc, Unsupported> {
        if args.trailing_punct() {
            return Err("an argument list ends with a comma".to_owned());
        }
        if let [Expr::Closure(closure)] = args.iter().collect::<Vec<_>>()[..] {
            if !self.has_comments_before(closure) {
                return Ok(RcDoc::text("(").append(self.closure(closure)?).append(")"));
            }
        }
        let args = args
            .iter()
            .map(|e| self.commented(e))
            .collect::<Result<_, _>>()?;
        Ok(list("(", args, ")").group())
    }

    fn closure(&self, closure: &syn::ExprClosure) -> Result<Doc, Unsupported> {
        let plain = closure.lifetimes.is_none()
            && closure.constness.is_none()
            && closure.movability.is_none()
            && closure.asyncness.is_none()
            && closure.capture.is_none()
            && closure.attrs.is_empty();
        if !plain {
            return Err("a closure has a modifier".to_owned());
        }
        if closure.inputs.trailing_punct() {
            return Err("a closure's parameters end with a comma".to_owned());
        }
        let params = closure
            .inputs
            .iter()
            .map(|p| self.leaf(p))
            .collect::<Result<Vec<_>, _>>()?;
        let header = if params.is_empty() {
            // `| |` and `||` are different tokens.
            let start = self.lines.offset(closure.or1_token.span().start());
            RcDoc::text(match self.lines.text[start..].starts_with("||") {
                true => "||",
                false => "| |",
            })
        } else {
            list("|", params, "|").group()
        };
        match &closure.output {
            // A block body stays on the header's line: `|x| {` and the body below it.
            syn::ReturnType::Default => match &*closure.body {
                Expr::Block(block) => Ok(header.append(" ").append(self.block(block)?).group()),
                body => {
                    let body = RcDoc::line().append(self.commented(body)?).nest(4);
                    Ok(header.append(body).group())
                }
            },
            syn::ReturnType::Type(arrow, ty) => {
                let Expr::Block(block) = &*closure.body else {
                    return Err("a closure with a return type has no block".to_owned());
                };
                Ok(header
                    .append(" ")
                    .append(self.leaf(arrow)?)
                    .append(" ")
                    .append(self.leaf(&**ty)?)
                    .append(" ")
                    .append(self.block(block)?)
                    .group())
            }
        }
    }
}

impl Printer<'_> {
    /// The first line of `node`'s text, to name it in a report.
    fn head(&self, node: &impl Spanned) -> String {
        let span = node.span();
        let start = self.lines.offset(span.start());
        let end = self.lines.offset(span.end());
        let text = &self.lines.text[start..end];
        text.lines().next().unwrap_or("").chars().take(40).collect()
    }
}

/// Whether `expr` is a closure or a call whose only argument is one, which a region's
/// parentheses hug: `ensures(forall(|x: Int|` stays on one line and the body breaks.
fn ends_in_closure(expr: &Expr) -> bool {
    match expr {
        Expr::Closure(_) => true,
        Expr::Call(call) => matches!(call.args.iter().collect::<Vec<_>>()[..], [Expr::Closure(_)]),
        _ => false,
    }
}

/// `open`, `items` one per line indented by four, and `close`, or all on one line.
fn list(open: &'static str, items: Vec<Doc>, close: &'static str) -> Doc {
    let items = RcDoc::intersperse(items, RcDoc::text(",").append(RcDoc::line()));
    RcDoc::text(open)
        .append(RcDoc::line_().append(items).nest(4))
        .append(RcDoc::line_())
        .append(close)
}

/// The operands and operators of the chain of `op` that `binary` heads.
fn flatten<'e>(
    binary: &'e syn::ExprBinary,
    op: &BinOp,
    operands: &mut Vec<&'e Expr>,
    ops: &mut Vec<&'e BinOp>,
) {
    let right_nested = matches!(op, BinOp::ShrAssign(_));
    match same_chain(&binary.left, op) {
        Some(left) if !right_nested => flatten(left, op, operands, ops),
        _ => operands.push(&binary.left),
    }
    ops.push(&binary.op);
    match same_chain(&binary.right, op) {
        Some(right) if right_nested => flatten(right, op, operands, ops),
        _ => operands.push(&binary.right),
    }
}

/// `expr` as a link of the chain of `op`.
fn same_chain<'e>(expr: &'e Expr, op: &BinOp) -> Option<&'e syn::ExprBinary> {
    match expr {
        Expr::Binary(b) if same_level(&b.op, op) && b.attrs.is_empty() => Some(b),
        _ => None,
    }
}

/// `expr` without the parentheses around it.
fn strip_parens(mut expr: &Expr) -> &Expr {
    while let Expr::Paren(paren) = expr {
        expr = &paren.expr;
    }
    expr
}

/// `expr` as an operand of `parent` that is laid out as a block where it does not fit: a chain
/// of an operator binding tighter, and whether it is parenthesised in the source.
fn as_group<'e>(parent: &BinOp, expr: &'e Expr) -> Option<(&'e syn::ExprBinary, bool)> {
    match expr {
        Expr::Binary(b) if b.attrs.is_empty() && binds_tighter(&b.op, parent) => Some((b, false)),
        Expr::Paren(p) if p.attrs.is_empty() => match &*p.expr {
            Expr::Binary(b) if b.attrs.is_empty() => Some((b, true)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `op` binds tighter than `parent`; an operator this does not know binds no tighter.
pub(crate) fn binds_tighter(op: &BinOp, parent: &BinOp) -> bool {
    matches!((precedence(op), precedence(parent)), (Some(a), Some(b)) if a > b)
}

/// How tightly `op` binds, as in Rust; `>>=`, which stands for `==>`, is the loosest. syn's
/// `BinOp` is `non_exhaustive`, so an operator a later syn adds has none, and its chain is
/// kept as written.
fn precedence(op: &BinOp) -> Option<u8> {
    Some(match op {
        BinOp::AddAssign(_)
        | BinOp::SubAssign(_)
        | BinOp::MulAssign(_)
        | BinOp::DivAssign(_)
        | BinOp::RemAssign(_)
        | BinOp::BitXorAssign(_)
        | BinOp::BitAndAssign(_)
        | BinOp::BitOrAssign(_)
        | BinOp::ShlAssign(_)
        | BinOp::ShrAssign(_) => 0,
        BinOp::Or(_) => 1,
        BinOp::And(_) => 2,
        BinOp::Eq(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Ne(_) | BinOp::Ge(_) | BinOp::Gt(_) => {
            3
        }
        BinOp::BitOr(_) => 4,
        BinOp::BitXor(_) => 5,
        BinOp::BitAnd(_) => 6,
        BinOp::Shl(_) | BinOp::Shr(_) => 7,
        BinOp::Add(_) | BinOp::Sub(_) => 8,
        BinOp::Mul(_) | BinOp::Div(_) | BinOp::Rem(_) => 9,
        _ => return None,
    })
}

/// The connectives of formulas, whose chains keep their operators flush with the first operand.
fn is_logical(op: &BinOp) -> bool {
    matches!(op, BinOp::And(_) | BinOp::Or(_) | BinOp::ShrAssign(_))
}

fn same_op(a: &BinOp, b: &BinOp) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b)
}

/// Whether `a` and `b` are links of one chain: the same operator, or two operators of the
/// arithmetic and bit levels that bind equally (`a - b + c` is one chain of `+` and `-`).
fn same_level(a: &BinOp, b: &BinOp) -> bool {
    same_op(a, b) || (is_fill(a) && is_fill(b) && precedence(a) == precedence(b))
}

/// The operators whose chains are filled: the arithmetic, bit and shift operators, which bind
/// tighter than the comparisons.
fn is_fill(op: &BinOp) -> bool {
    matches!(precedence(op), Some(level) if level >= 4)
}

/// The last operand of a chain as the break of its overflow layout.
struct Bracketed {
    doc: Doc,
    /// The width of what stands before the break.
    open_width: usize,
    /// The width of the parentheses the printer adds, which the flat layout does not show.
    added_width: usize,
}

/// An operand of a chain, the operator before it (the first has none) and its width on one
/// line.
struct Unit {
    op: Option<String>,
    /// The comment lines before the operator.
    comments: Doc,
    doc: Doc,
    width: usize,
}

/// The layouts of a chain.
#[derive(Clone)]
struct Chain {
    /// The operands, each after the operator before it.
    lines: Doc,
    units: usize,
    overflow: Option<Overflow>,
}

/// The layout of a chain whose head stays on one line and whose last operand holds the break.
#[derive(Clone)]
struct Overflow {
    /// The width of the head, up to the opening bracket of the last operand.
    head_width: usize,
    /// The width of the last operand and its operator on one line.
    last_width: usize,
    doc: Doc,
}

/// How the overflow layout of a chain stands in its place.
struct Setting {
    /// What stands around the layout: the parentheses of a parenthesised chain.
    open: Doc,
    close: Doc,
    /// The columns that stand before the head, and that the head counts.
    before: usize,
    /// The indent of the layout from the line it starts on: its brackets are laid out for a line
    /// whose indent is the layout's own, which a chain on a continuation line is not.
    nest: usize,
}

impl Setting {
    /// For a chain that starts its own line, with nothing around it.
    fn bare() -> Self {
        Setting {
            open: RcDoc::nil(),
            close: RcDoc::nil(),
            before: 0,
            nest: 0,
        }
    }
}

impl Chain {
    /// `block` where the chain has no overflow layout, its head does not fit on the line where
    /// it starts (after `before` more columns), or its last operand fits on a line of its own
    /// (indented by `continuation` from the line the chain is laid out at); the overflow layout
    /// as `setting` sets it otherwise.
    fn choose(&self, block: Doc, setting: Setting, continuation: usize) -> Doc {
        let Some(overflow) = &self.overflow else {
            return block;
        };
        let head_width = overflow.head_width + setting.before;
        let last_width = overflow.last_width;
        let layout = setting
            .open
            .append(overflow.doc.clone())
            .append(setting.close)
            .nest(setting.nest as isize);
        RcDoc::nesting(move |indent| {
            let (layout, block) = (layout.clone(), block.clone());
            RcDoc::column(move |column| {
                let head_fits = column + head_width <= crate::WIDTH;
                let last_fits_alone = indent + continuation + last_width <= crate::WIDTH;
                match head_fits && !last_fits_alone {
                    true => layout.clone(),
                    false => block.clone(),
                }
            })
        })
    }
}

/// The width of `doc` on one line.
fn flat_width(doc: &Doc) -> usize {
    let mut out = String::new();
    doc.render_fmt(usize::MAX / 2, &mut out)
        .expect("writing to a String does not fail");
    out.len()
}

/// The indent of the lines after the first of a block, from the indent where its head line is
/// set: four, or nothing where the head line's block has set it (`indent_set_by_head`).
fn continuation(indent_set_by_head: bool) -> usize {
    match indent_set_by_head {
        true => 0,
        false => 4,
    }
}

/// The operands one per line, each operator at the head of its line. The operators of the
/// connectives stand flush with the first operand, the others are indented by four (or by
/// nothing more where `indent_set_by_head`).
fn one_per_line(units: Vec<Unit>, flush: bool, indent_set_by_head: bool) -> Doc {
    let mut units = units.into_iter();
    let first = units.next().expect("a chain has an operand").doc;
    let mut rest = RcDoc::nil();
    for unit in units {
        let op = unit.op.expect("a unit after the first has an operator");
        rest = rest.append(
            RcDoc::line()
                .append(unit.comments)
                .append(op)
                .append(" ")
                .append(unit.doc),
        );
    }
    first.append(rest.nest(if flush {
        0
    } else {
        continuation(indent_set_by_head)
    } as isize))
}

/// The operands packed onto lines: each operand follows the one before on its line where it
/// fits there, and otherwise starts a line, as does the operand after one that does not fit
/// on a line and so breaks inside. The operators stand at the head of their operands.
fn fill(units: Vec<Unit>, indent_set_by_head: bool) -> Doc {
    let first = units[0].doc.clone();
    let first_width = units[0].width;
    let rest = Rc::new(units.into_iter().skip(1).collect::<Vec<_>>());
    RcDoc::column(move |column| {
        let broken = column + first_width > crate::WIDTH;
        first.clone().append(
            fill_rest(rest.clone(), 0, broken).nest(continuation(indent_set_by_head) as isize),
        )
    })
}

/// The operands from `rest[next]` on, where `broken` tells that the operand before them breaks.
fn fill_rest(rest: Rc<Vec<Unit>>, next: usize, broken: bool) -> Doc {
    if next == rest.len() {
        return RcDoc::nil();
    }
    RcDoc::nesting(move |indent| {
        let rest = rest.clone();
        RcDoc::column(move |column| {
            let unit = &rest[next];
            let op = unit
                .op
                .clone()
                .expect("a unit after the first has an operator");
            let head = op.len() + 1;
            let operand = RcDoc::text(op).append(" ").append(unit.doc.clone());
            if next + 1 == rest.len() {
                // Only the last operand has text after it that counts for its width, which the
                // group of the renderer takes into account.
                return match broken {
                    true => RcDoc::line().append(operand),
                    false => RcDoc::line().append(operand).group(),
                };
            }
            let fits = column + 1 + head + unit.width <= crate::WIDTH;
            let starts_line = broken || !fits;
            let start = match starts_line {
                true => indent + head,
                false => column + 1 + head,
            };
            let separator = match starts_line {
                true => RcDoc::line(),
                false => RcDoc::text(" "),
            };
            separator.append(operand).append(fill_rest(
                rest.clone(),
                next + 1,
                start + unit.width > crate::WIDTH,
            ))
        })
    })
}

/// Whether `expr` has an attribute, which the printer would lose: every variant is listed, so
/// that none is forgotten.
fn has_attrs(expr: &Expr) -> bool {
    match expr {
        Expr::Array(e) => !e.attrs.is_empty(),
        Expr::Assign(e) => !e.attrs.is_empty(),
        Expr::Async(e) => !e.attrs.is_empty(),
        Expr::Await(e) => !e.attrs.is_empty(),
        Expr::Binary(e) => !e.attrs.is_empty(),
        Expr::Block(e) => !e.attrs.is_empty(),
        Expr::Break(e) => !e.attrs.is_empty(),
        Expr::Call(e) => !e.attrs.is_empty(),
        Expr::Cast(e) => !e.attrs.is_empty(),
        Expr::Closure(e) => !e.attrs.is_empty(),
        Expr::Const(e) => !e.attrs.is_empty(),
        Expr::Continue(e) => !e.attrs.is_empty(),
        Expr::Field(e) => !e.attrs.is_empty(),
        Expr::ForLoop(e) => !e.attrs.is_empty(),
        Expr::Group(e) => !e.attrs.is_empty(),
        Expr::If(e) => !e.attrs.is_empty(),
        Expr::Index(e) => !e.attrs.is_empty(),
        Expr::Let(e) => !e.attrs.is_empty(),
        Expr::Lit(e) => !e.attrs.is_empty(),
        Expr::Loop(e) => !e.attrs.is_empty(),
        Expr::Macro(e) => !e.attrs.is_empty(),
        Expr::Match(e) => !e.attrs.is_empty(),
        Expr::MethodCall(e) => !e.attrs.is_empty(),
        Expr::Paren(e) => !e.attrs.is_empty(),
        Expr::Path(e) => !e.attrs.is_empty(),
        Expr::Range(e) => !e.attrs.is_empty(),
        Expr::RawAddr(e) => !e.attrs.is_empty(),
        Expr::Reference(e) => !e.attrs.is_empty(),
        Expr::Repeat(e) => !e.attrs.is_empty(),
        Expr::Return(e) => !e.attrs.is_empty(),
        Expr::Struct(e) => !e.attrs.is_empty(),
        Expr::Try(e) => !e.attrs.is_empty(),
        Expr::TryBlock(e) => !e.attrs.is_empty(),
        Expr::Tuple(e) => !e.attrs.is_empty(),
        Expr::Unary(e) => !e.attrs.is_empty(),
        Expr::Unsafe(e) => !e.attrs.is_empty(),
        Expr::While(e) => !e.attrs.is_empty(),
        Expr::Yield(e) => !e.attrs.is_empty(),
        Expr::Infer(e) => !e.attrs.is_empty(),
        // Tokens syn did not parse have no attributes to speak of.
        Expr::Verbatim(_) => false,
        // syn's `Expr` is `non_exhaustive`: a form a later syn adds is taken to have none, and
        // is not laid out either (see `expr_at`).
        _ => false,
    }
}
