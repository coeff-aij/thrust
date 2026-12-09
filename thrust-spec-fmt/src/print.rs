//! The layout of a formula, as a Wadler-style document of the `pretty` crate, as verusfmt lays
//! out Verus syntax. A group is printed on one line where it fits in [`crate::WIDTH`] and is
//! broken otherwise:
//!
//! - a chain of one binary operator puts each operator at the head of a line (`&&`, `||`, `==>`,
//!   `+`, and the comparisons). The operators of `&&`, `||` and `==>` stand flush with the first
//!   operand; those of the other operators are indented by four;
//! - a chain breaks only at its own operators, and the group of a lower-precedence operator breaks
//!   first: `a && b ==> c` breaks before `==>` and keeps `a && b` on a line while that fits;
//! - an operand that is a chain of a higher-precedence operator and does not fit on a line is
//!   wrapped in parentheses, with its lines indented by four inside them, so that its grouping
//!   shows; parentheses the source has around a chain, as an operand or under `!`, are used in the
//!   same way and never removed, so a formula formatted once keeps the parentheses it was given;
//! - two adjacent conjuncts that bound one operand (`0 <= x && x < n`) are one unit of a `&&`
//!   chain and never separated;
//! - the arguments of a call, of a region, and the parameters of a closure go one per line,
//!   indented by four, with the closing delimiter on a line of its own;
//! - a call whose only argument is a closure (`forall(|x: Int| ..)`) keeps the closure's header
//!   on its line and breaks before the body;
//! - paths, literals, types, patterns and macro calls (`old!(x)`) are printed as written.
//!
//! The printer reads a formula parsed from the region's text with `==>` replaced by `>>=`, and
//! prints every token from the original text, so `==>` comes back as written.

use pretty::RcDoc;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{BinOp, Expr};

use crate::{LineIndex, GROUP_CLOSE, GROUP_OPEN};

type Doc<'a> = RcDoc<'a, ()>;

/// Why a region is kept as written.
type Unsupported = String;

pub(crate) fn render(doc: Doc<'_>) -> String {
    let mut out = String::new();
    doc.render_fmt(crate::WIDTH, &mut out)
        .expect("writing to a String does not fail");
    out
}

pub(crate) struct Printer<'a> {
    lines: LineIndex<'a>,
}

impl<'a> Printer<'a> {
    /// A printer of formulas whose tokens are read from `text`.
    pub(crate) fn new(text: &'a str) -> Self {
        Printer {
            lines: LineIndex::new(text),
        }
    }

    /// `(args)suffix` of a region whose text, with `==>` stood in for, is `stand_in`.
    pub(crate) fn region_args(
        &self,
        stand_in: &str,
        suffix: &'a str,
    ) -> Result<Doc<'a>, Unsupported> {
        use syn::parse::Parser as _;
        let args = Punctuated::<Expr, syn::Token![,]>::parse_terminated
            .parse_str(stand_in)
            .map_err(|e| format!("it does not parse: {e}"))?;
        if args.trailing_punct() {
            return Err("it ends with a comma".to_owned());
        }
        if let [arg] = args.iter().collect::<Vec<_>>()[..] {
            if ends_in_closure(arg) {
                return Ok(RcDoc::text("(")
                    .append(self.expr(arg)?)
                    .append(")")
                    .append(RcDoc::text(suffix)));
            }
        }
        let args = args
            .iter()
            .map(|e| self.expr(e))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(list("(", args, ")").append(RcDoc::text(suffix)).group())
    }

    /// `{ body }suffix` of a function body that is one formula.
    pub(crate) fn region_body(
        &self,
        stand_in: &str,
        suffix: &'a str,
    ) -> Result<Doc<'a>, Unsupported> {
        let body: Expr = syn::parse_str(stand_in).map_err(|e| format!("it does not parse: {e}"))?;
        Ok(RcDoc::text("{")
            .append(RcDoc::hardline().append(self.expr(&body)?).nest(4))
            .append(RcDoc::hardline())
            .append("}")
            .append(RcDoc::text(suffix)))
    }

    /// The text between `before` and `after` as written, such as the ` .` of `x.0 .1`, where
    /// `x.0.1` would lex `0.1` as one literal.
    fn between(&self, before: &impl Spanned, after: &impl Spanned) -> Result<Doc<'a>, Unsupported> {
        let start = self.lines.offset(before.span().end());
        let end = self.lines.offset(after.span().start());
        let text = &self.lines.text[start..end];
        if text.contains('\n') {
            return Err("a field access spans several lines".to_owned());
        }
        Ok(RcDoc::text(text))
    }

    /// `node` as written, which must be on one line.
    fn leaf(&self, node: &impl Spanned) -> Result<Doc<'a>, Unsupported> {
        let span = node.span();
        let start = self.lines.offset(span.start());
        let end = self.lines.offset(span.end());
        let text = &self.lines.text[start..end];
        if text.contains('\n') {
            return Err(format!("`{}` spans several lines", self.head(node)));
        }
        Ok(RcDoc::text(text))
    }

    fn expr(&self, expr: &Expr) -> Result<Doc<'a>, Unsupported> {
        if has_attrs(expr) {
            return Err("an expression has an attribute".to_owned());
        }
        match expr {
            Expr::Binary(binary) => self.chain(binary),
            Expr::Unary(unary) => Ok(self.leaf(&unary.op)?.append(self.expr(&unary.expr)?)),
            Expr::Paren(paren) => match &*paren.expr {
                Expr::Binary(binary) if binary.attrs.is_empty() => self.grouped(binary, true),
                inner => Ok(RcDoc::text("(").append(self.expr(inner)?).append(")")),
            },
            Expr::Group(group) => self.expr(&group.expr),
            Expr::Call(call) => Ok(self.expr(&call.func)?.append(self.args(&call.args)?)),
            Expr::MethodCall(call) => {
                let mut doc = self
                    .expr(&call.receiver)?
                    .append(".")
                    .append(self.leaf(&call.method)?);
                if let Some(turbofish) = &call.turbofish {
                    doc = doc.append(self.leaf(turbofish)?);
                }
                Ok(doc.append(self.args(&call.args)?))
            }
            Expr::Field(field) => Ok(self
                .expr(&field.base)?
                .append(self.between(&field.base, &field.member)?)
                .append(self.leaf(&field.member)?)),
            Expr::Index(index) => Ok(self
                .expr(&index.expr)?
                .append("[")
                .append(self.expr(&index.index)?)
                .append("]")),
            Expr::Reference(reference) => {
                let mutability = if reference.mutability.is_some() {
                    "&mut "
                } else {
                    "&"
                };
                Ok(RcDoc::text(mutability).append(self.expr(&reference.expr)?))
            }
            Expr::Cast(cast) => Ok(self
                .expr(&cast.expr)?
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
            _ => Err(format!(
                "the printer does not lay out `{}`",
                self.head(expr)
            )),
        }
    }

    /// A chain of one operator: `==>` (stood in by `>>=`) nests to the right, every other
    /// operator to the left.
    fn chain(&self, binary: &syn::ExprBinary) -> Result<Doc<'a>, Unsupported> {
        Ok(self.chain_lines(binary)?.0.group())
    }

    /// The lines of a chain and its number of units, without the group that lays them out. A unit
    /// is an operand, or two conjuncts that bound one operand.
    fn chain_lines(&self, binary: &syn::ExprBinary) -> Result<(Doc<'a>, usize), Unsupported> {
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
            let pair = matches!(binary.op, BinOp::And(_))
                && i + 1 < operands.len()
                && self.bound_pair(operands[i], operands[i + 1]);
            let unit = if pair {
                i += 2;
                self.expr(operands[start])?
                    .append(" ")
                    .append(self.leaf(ops[start])?)
                    .append(" ")
                    .append(self.expr(operands[start + 1])?)
            } else {
                i += 1;
                self.operand(&binary.op, operands[start])?
            };
            // The operator before a unit is the one before its first operand.
            let op = match start {
                0 => None,
                _ => Some(self.leaf(ops[start - 1])?),
            };
            units.push((op, unit));
        }
        let count = units.len();
        let mut units = units.into_iter();
        let (_, first) = units.next().expect("a chain has an operand");
        let mut rest = RcDoc::nil();
        for (op, unit) in units {
            let op = op.expect("a unit after the first has an operator");
            rest = rest.append(RcDoc::line().append(op).append(" ").append(unit));
        }
        // The operators of the connectives stand flush, and so do those after a first operand
        // that may be a block, whose closing parenthesis is flush with them.
        let flush = is_logical(&binary.op) || as_group(&binary.op, operands[0]).is_some();
        let indent = if flush { 0 } else { 4 };
        Ok((first.append(rest.nest(indent)), count))
    }

    /// An operand of the operator `parent`: one that is a chain of an operator binding tighter
    /// lays out as a block of its own where it does not fit (see [`Self::grouped`]).
    fn operand(&self, parent: &BinOp, expr: &Expr) -> Result<Doc<'a>, Unsupported> {
        match as_group(parent, expr) {
            Some((binary, false)) => self.grouped(binary, false),
            Some((_, true)) | None => self.expr(expr),
        }
    }

    /// `binary` as a block where it does not fit: `(`, its lines indented by four, `)`. The
    /// parentheses are the source's where `written`, and otherwise the printer's, which show
    /// only in the broken layout.
    fn grouped(&self, binary: &syn::ExprBinary, written: bool) -> Result<Doc<'a>, Unsupported> {
        let (lines, units) = self.chain_lines(binary)?;
        let (open, close) = match written {
            true => (RcDoc::text("("), RcDoc::text(")")),
            false => (
                RcDoc::text(GROUP_OPEN).flat_alt(RcDoc::nil()),
                RcDoc::text(GROUP_CLOSE).flat_alt(RcDoc::nil()),
            ),
        };
        if units == 1 {
            // One unit has no line to break at; only the written parentheses stay.
            return Ok(match written {
                true => RcDoc::text("(").append(lines).append(")"),
                false => lines,
            });
        }
        Ok(open
            .append(RcDoc::line_().append(lines).nest(4))
            .append(RcDoc::line_())
            .append(close)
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
    fn block(&self, block: &syn::ExprBlock) -> Result<Doc<'a>, Unsupported> {
        if !block.attrs.is_empty() || block.label.is_some() {
            return Err("a block has an attribute or a label".to_owned());
        }
        Ok(self.braced(&block.block)?.group())
    }

    fn braced(&self, block: &syn::Block) -> Result<Doc<'a>, Unsupported> {
        let [syn::Stmt::Expr(expr, None)] = &block.stmts[..] else {
            return Err("a block is not one expression".to_owned());
        };
        Ok(RcDoc::text("{")
            .append(RcDoc::line().append(self.expr(expr)?).nest(4))
            .append(RcDoc::line())
            .append("}"))
    }

    /// `if c { a } else { b }`, on one line or with each branch on lines of its own; an
    /// `else if` chain breaks as a whole.
    fn expr_if(&self, expr_if: &syn::ExprIf) -> Result<Doc<'a>, Unsupported> {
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

    fn args(&self, args: &Punctuated<Expr, syn::Token![,]>) -> Result<Doc<'a>, Unsupported> {
        if args.trailing_punct() {
            return Err("an argument list ends with a comma".to_owned());
        }
        if let [Expr::Closure(closure)] = args.iter().collect::<Vec<_>>()[..] {
            return Ok(RcDoc::text("(").append(self.closure(closure)?).append(")"));
        }
        let args = args
            .iter()
            .map(|e| self.expr(e))
            .collect::<Result<_, _>>()?;
        Ok(list("(", args, ")").group())
    }

    fn closure(&self, closure: &syn::ExprClosure) -> Result<Doc<'a>, Unsupported> {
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
            RcDoc::text("||")
        } else {
            list("|", params, "|").group()
        };
        match &closure.output {
            // A block body stays on the header's line: `|x| {` and the body below it.
            syn::ReturnType::Default => match &*closure.body {
                Expr::Block(block) => Ok(header.append(" ").append(self.block(block)?).group()),
                body => {
                    let body = RcDoc::line().append(self.expr(body)?).nest(4);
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
fn list<'a>(open: &'a str, items: Vec<Doc<'a>>, close: &'a str) -> Doc<'a> {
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
        Expr::Binary(b) if same_op(&b.op, op) && b.attrs.is_empty() => Some(b),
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

fn has_attrs(expr: &Expr) -> bool {
    match expr {
        Expr::Binary(e) => !e.attrs.is_empty(),
        Expr::Unary(e) => !e.attrs.is_empty(),
        Expr::Paren(e) => !e.attrs.is_empty(),
        Expr::Call(e) => !e.attrs.is_empty(),
        Expr::MethodCall(e) => !e.attrs.is_empty(),
        Expr::Field(e) => !e.attrs.is_empty(),
        Expr::Index(e) => !e.attrs.is_empty(),
        Expr::Reference(e) => !e.attrs.is_empty(),
        Expr::Cast(e) => !e.attrs.is_empty(),
        Expr::Closure(e) => !e.attrs.is_empty(),
        Expr::Tuple(e) => !e.attrs.is_empty(),
        Expr::Lit(e) => !e.attrs.is_empty(),
        Expr::Path(e) => !e.attrs.is_empty(),
        Expr::Macro(e) => !e.attrs.is_empty(),
        Expr::Group(e) => !e.attrs.is_empty(),
        _ => false,
    }
}
