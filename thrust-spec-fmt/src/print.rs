//! The layout of a formula, as a Wadler-style document of the `pretty` crate, as verusfmt lays
//! out Verus syntax. A group is printed on one line where it fits in [`crate::WIDTH`] and is
//! broken otherwise:
//!
//! - a chain of one binary operator puts each operator at the head of a line, indented by four
//!   (`&&`, `||`, `==>`, `+`, and the comparisons);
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

use crate::LineIndex;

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
            Expr::Paren(paren) => Ok(RcDoc::text("(").append(self.expr(&paren.expr)?).append(")")),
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
        let mut operands = vec![];
        let mut ops = vec![];
        flatten(binary, &binary.op, &mut operands, &mut ops);
        let mut rest = RcDoc::nil();
        for (op, operand) in ops.iter().zip(&operands[1..]) {
            rest = rest.append(
                RcDoc::line()
                    .append(self.leaf(*op)?)
                    .append(" ")
                    .append(self.expr(operand)?),
            );
        }
        Ok(self.expr(operands[0])?.append(rest.nest(4)).group())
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
