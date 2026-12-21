//! What a linter reports about how a specification is written, decided on the syntax tree of the
//! source text, not on what a compiler made of it. For now: the rewrite of a negated disjunction
//! into an implication (`!a || b` is `a ==> b`).
//!
//! Where parentheses go is read off the tree, never guessed from spans: a premise keeps its own
//! parentheses unless the operator it holds binds tighter than `&&`, and the implication is
//! parenthesised unless its parent in the tree takes a whole expression (a call argument, a
//! closure body, a block, a conclusion of `==>`, ...). `==>` is parsed as `>>=`, as in the
//! formatter, so that it binds loosest and to the right.

use std::ops::Range;

use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{BinOp, Expr, UnOp};

use crate::regions::{self, Kind, LineIndex, PathPolicy};

/// An operand written as `text`, which stands in parentheses where `parenthesized`.
struct Part {
    text: String,
    parenthesized: bool,
}

impl Part {
    fn formula(&self) -> String {
        match self.parenthesized {
            true => format!("({})", self.text),
            false => self.text.clone(),
        }
    }
}

/// A disjunction of a specification that is written as an implication.
pub struct Implication {
    /// The bytes it stands in, with the parentheses around it that the source has.
    pub replace: Range<usize>,
    /// The bytes of the disjunction itself, without those parentheses.
    pub node: Range<usize>,
    premise: Vec<Part>,
    conclusion: Part,
    wrap: bool,
}

impl Implication {
    /// `a && b ==> c`, in parentheses where its place needs them.
    pub fn formula(&self) -> String {
        let premise: Vec<String> = self.premise.iter().map(Part::formula).collect();
        let implication = format!("{} ==> {}", premise.join(" && "), self.conclusion.formula());
        match self.wrap {
            true => format!("({implication})"),
            false => implication,
        }
    }

    /// `implies(a && b, c)`, for a body where `==>` does not parse; a call needs no parentheses
    /// around its arguments.
    pub fn call(&self) -> String {
        let premise = match &self.premise[..] {
            [one] => one.text.clone(),
            many => many
                .iter()
                .map(Part::formula)
                .collect::<Vec<_>>()
                .join(" && "),
        };
        format!("implies({premise}, {})", self.conclusion.text)
    }
}

/// The implications the specifications of the Rust source `src` write as negated disjunctions,
/// outermost first: one holding another is a single entry, whose text keeps the inner as written.
/// Only the regions of [`regions::find`] are read, a path counting by its last segment (the caller
/// says which of them are specifications); fails where `src` does not parse.
pub fn negated_implications(src: &str) -> Result<Vec<Implication>, String> {
    let file = syn::parse_file(src).map_err(|e| e.to_string())?;
    let lines = LineIndex::new(src);
    let mut found = vec![];
    for region in regions::find(&file, &lines, &PathPolicy::LastSegment) {
        let inner = &src[region.open + 1..region.close];
        if inner.contains(">>=") {
            continue;
        }
        let stand_in = inner.replace("==>", ">>=");
        let exprs = match region.kind {
            Kind::Args => syn::parse::Parser::parse_str(
                Punctuated::<Expr, syn::Token![,]>::parse_terminated,
                &stand_in,
            )
            .map(|args| args.into_iter().collect::<Vec<_>>()),
            Kind::Body => syn::parse_str::<Expr>(&stand_in).map(|e| vec![e]),
        };
        let Ok(exprs) = exprs else {
            continue;
        };
        let mut walk = Walk {
            src,
            lines: LineIndex::new(&stand_in),
            base: region.open + 1,
            parents: vec![],
            found: vec![],
        };
        exprs.iter().for_each(|e| walk.visit_expr(e));
        found.extend(walk.found);
    }
    found.sort_by_key(|i| (i.replace.start, i.replace.end));
    found.dedup_by_key(|i| i.replace.clone());
    Ok(found)
}

struct Walk<'a, 'ast> {
    src: &'a str,
    lines: LineIndex<'a>,
    /// Where the region's text starts in `src`.
    base: usize,
    parents: Vec<&'ast Expr>,
    found: Vec<Implication>,
}

impl<'ast> Visit<'ast> for Walk<'_, 'ast> {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let Some(implication) = self.implication(expr) {
            self.found.push(implication);
            return;
        }
        self.parents.push(expr);
        match strip_parens(expr) {
            // The links of a chain are not disjunctions of their own: a chain with no negated
            // disjunct to start with has none in its prefix either.
            Expr::Binary(b) if matches!(b.op, BinOp::Or(_)) && b.attrs.is_empty() => {
                for operand in disjuncts(b) {
                    self.visit_expr(operand);
                }
            }
            _ => syn::visit::visit_expr(self, expr),
        }
        self.parents.pop();
    }
}

impl<'ast> Walk<'_, 'ast> {
    fn range(&self, node: &impl Spanned) -> Range<usize> {
        let span = node.span();
        self.base + self.lines.offset(span.start())..self.base + self.lines.offset(span.end())
    }

    fn text(&self, range: Range<usize>) -> String {
        self.src[range].to_owned()
    }

    /// `expr` (with the parentheses around it) as an implication, if it is a disjunction that
    /// starts with a negated disjunct and has another after them.
    fn implication(&self, expr: &'ast Expr) -> Option<Implication> {
        let Expr::Binary(chain) = strip_parens(expr) else {
            return None;
        };
        if !matches!(chain.op, BinOp::Or(_)) || !chain.attrs.is_empty() {
            return None;
        }
        let all = disjuncts(chain);
        let negated: Vec<&Expr> = all
            .iter()
            .map_while(|d| match d {
                Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => Some(&*u.expr),
                _ => None,
            })
            .collect();
        if negated.is_empty() || negated.len() == all.len() {
            return None;
        }
        let replace = self.range(expr);
        let written = &self.src[replace.clone()];
        if written.contains("//") || written.contains("/*") {
            return None;
        }
        let premise = negated.iter().map(|n| self.premise(n)).collect();
        let rest = &all[negated.len()..];
        let conclusion = match rest {
            [Expr::Paren(paren)] => Part {
                text: self.text(self.range(strip_parens(&paren.expr))),
                parenthesized: true,
            },
            _ => Part {
                text: self.text(self.range(rest[0]).start..self.range(rest[rest.len() - 1]).end),
                parenthesized: false,
            },
        };
        Some(Implication {
            node: self.range(chain),
            replace,
            premise,
            conclusion,
            wrap: self.needs_parentheses(expr),
        })
    }

    /// A negated disjunct's operand as a conjunct: its parentheses are dropped where `&&` binds
    /// looser than what they enclose.
    fn premise(&self, operand: &Expr) -> Part {
        match operand {
            Expr::Paren(paren) => {
                let inner = strip_parens(&paren.expr);
                Part {
                    text: self.text(self.range(inner)),
                    parenthesized: !takes_conjunction_operand(inner),
                }
            }
            other => Part {
                text: self.text(self.range(other)),
                parenthesized: false,
            },
        }
    }

    /// Whether an implication in `expr`'s place needs parentheses: `==>` binds loosest, so it
    /// needs none only where the parent takes a whole expression.
    fn needs_parentheses(&self, expr: &Expr) -> bool {
        let is = |e: &Expr| std::ptr::eq(e, expr);
        match self.parents.last() {
            None => false,
            Some(Expr::Call(call)) => !call.args.iter().any(is),
            Some(Expr::MethodCall(call)) => !call.args.iter().any(is),
            Some(Expr::Closure(closure)) => !is(&closure.body),
            Some(Expr::Binary(b)) => !(matches!(b.op, BinOp::ShrAssign(_)) && is(&b.right)),
            Some(Expr::Assign(assign)) => !is(&assign.right),
            Some(
                Expr::Block(_)
                | Expr::Unsafe(_)
                | Expr::If(_)
                | Expr::Match(_)
                | Expr::Tuple(_)
                | Expr::Array(_)
                | Expr::Return(_)
                | Expr::Break(_),
            ) => false,
            Some(Expr::Index(index)) => !is(&index.index),
            // Any other parent (an operator, a cast, a field, a reference, ...) binds tighter.
            Some(_) => true,
        }
    }
}

/// The operands of the left-nested chain of `||` that `chain` heads; an operand in parentheses
/// is one operand.
fn disjuncts(chain: &syn::ExprBinary) -> Vec<&Expr> {
    let mut operands = match &*chain.left {
        Expr::Binary(left) if matches!(left.op, BinOp::Or(_)) && left.attrs.is_empty() => {
            disjuncts(left)
        }
        left => vec![left],
    };
    operands.push(&chain.right);
    operands
}

fn strip_parens(mut expr: &Expr) -> &Expr {
    while let Expr::Paren(paren) = expr {
        expr = &paren.expr;
    }
    expr
}

/// Whether `expr` is an operand of `&&` without parentheses: an operator binding tighter or
/// as tight, or an expression that is not an operator's.
fn takes_conjunction_operand(expr: &Expr) -> bool {
    match expr {
        Expr::Binary(b) => !matches!(
            b.op,
            BinOp::Or(_)
                | BinOp::ShrAssign(_)
                | BinOp::AddAssign(_)
                | BinOp::SubAssign(_)
                | BinOp::MulAssign(_)
                | BinOp::DivAssign(_)
                | BinOp::RemAssign(_)
                | BinOp::BitXorAssign(_)
                | BinOp::BitAndAssign(_)
                | BinOp::BitOrAssign(_)
                | BinOp::ShlAssign(_)
        ),
        Expr::Unary(_)
        | Expr::Call(_)
        | Expr::MethodCall(_)
        | Expr::Path(_)
        | Expr::Lit(_)
        | Expr::Field(_)
        | Expr::Index(_)
        | Expr::Macro(_)
        | Expr::Reference(_)
        | Expr::Tuple(_)
        | Expr::Array(_)
        | Expr::Paren(_) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn implication_at(src: &str, needle: &str) -> Option<String> {
        let found = negated_implications(src).unwrap();
        let at = src.find(needle).unwrap();
        found
            .iter()
            .find(|i| i.replace.contains(&at))
            .map(|i| i.formula())
    }

    #[test]
    fn implication_keeps_parentheses_inside_a_conjunction() {
        let src = "#[thrust_macros::requires(a && (!(m && l) || f) && b)]\nfn g() {}\n";
        assert_eq!(
            implication_at(src, "!(m").as_deref(),
            Some("(m && l ==> f)")
        );
    }

    #[test]
    fn implication_needs_no_parentheses_where_the_parent_takes_a_whole_expression() {
        let cases = [
            (
                "#[thrust_macros::requires(!a || b)]\nfn g() {}\n",
                "a ==> b",
            ),
            (
                "#[thrust_macros::requires(f(!a || b, c))]\nfn g() {}\n",
                "a ==> b",
            ),
            (
                "#[thrust_macros::requires(|x: i64| (!a || b))]\nfn g() {}\n",
                "a ==> b",
            ),
            (
                "#[thrust_macros::requires(!(a || b) || c)]\nfn g() {}\n",
                "(a || b) ==> c",
            ),
            (
                "#[thrust_macros::requires(!(a && b) || c || d)]\nfn g() {}\n",
                "a && b ==> c || d",
            ),
            (
                "#[thrust_macros::requires(!a || (b || c))]\nfn g() {}\n",
                "a ==> (b || c)",
            ),
        ];
        for (src, want) in cases {
            assert_eq!(implication_at(src, "!").as_deref(), Some(want), "{src}");
        }
    }

    #[test]
    fn implication_on_the_left_of_an_implication_is_parenthesised() {
        let src = "#[thrust_macros::requires((!a || b) ==> c)]\nfn g() {}\n";
        assert_eq!(implication_at(src, "!a").as_deref(), Some("(a ==> b)"));
        let src = "#[thrust_macros::requires(x && (!a || b) ==> c)]\nfn g() {}\n";
        assert_eq!(implication_at(src, "!a").as_deref(), Some("(a ==> b)"));
        let src = "#[thrust_macros::requires(c ==> (!a || b))]\nfn g() {}\n";
        assert_eq!(implication_at(src, "!a").as_deref(), Some("a ==> b"));
    }

    #[test]
    fn implication_is_not_reported_inside_a_reported_one_nor_for_all_negated() {
        let src = "#[thrust_macros::requires(!a || (!b || c))]\nfn g() {}\n";
        assert_eq!(negated_implications(src).unwrap().len(), 1);
        let src = "#[thrust_macros::requires(!a || !b)]\nfn g() {}\n";
        assert!(negated_implications(src).unwrap().is_empty());
    }
}
