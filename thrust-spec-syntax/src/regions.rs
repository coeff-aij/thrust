//! Finding the regions of a source file that hold a formula, and deciding which written paths name
//! a Thrust attribute or macro.
//!
//! A component states how it reads a written path as a [`PathPolicy`]: the formatter, which
//! rewrites text, takes `thrust_macros::x` and a bare `x` only where the file imports it
//! ([`PathPolicy::ImportAware`]); the driver's loader, which only decides whether an item gets
//! `#[thrust_macros::context]` and for which an extra one is harmless, takes any path that ends in
//! the name ([`PathPolicy::LastSegment`]).

use proc_macro2::{LineColumn, TokenStream, TokenTree};
use syn::visit::Visit;

use crate::names::{has_role, Role};

/// The names of `thrust_macros` a file imports.
pub enum Imported {
    All,
    Names(Vec<String>),
}

impl Imported {
    pub fn of(file: &syn::File) -> Self {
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

/// How a written path is matched against the names of Thrust.
pub enum PathPolicy {
    /// A path whose last segment is the name, however it is written.
    LastSegment,
    /// `thrust_macros::name`, or a bare `name` that the file imports from `thrust_macros`.
    ImportAware(Imported),
}

impl PathPolicy {
    /// Whether `path` names a name of Thrust that plays `role`.
    pub fn names(&self, path: &syn::Path, role: Role) -> bool {
        match self {
            PathPolicy::LastSegment => path
                .segments
                .last()
                .is_some_and(|segment| has_role(&segment.ident.to_string(), role)),
            PathPolicy::ImportAware(imported) => {
                let segments: Vec<String> =
                    path.segments.iter().map(|s| s.ident.to_string()).collect();
                match &segments[..] {
                    [krate, name] => krate == "thrust_macros" && has_role(name, role),
                    [name] => {
                        path.leading_colon.is_none()
                            && has_role(name, role)
                            && imported.contains(name)
                    }
                    _ => false,
                }
            }
        }
    }
}

/// Byte offsets of the lines of a text, to read proc-macro2's line and column positions.
pub struct LineIndex<'a> {
    /// The text indexed.
    pub text: &'a str,
    starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    pub fn new(text: &'a str) -> Self {
        let starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        LineIndex { text, starts }
    }

    /// The byte offset of `at`, whose column counts characters.
    pub fn offset(&self, at: LineColumn) -> usize {
        let start = self.starts[at.line - 1];
        self.text[start..]
            .char_indices()
            .nth(at.column)
            .map_or(self.text.len(), |(i, _)| start + i)
    }

    /// The line (from 1) that holds the byte `offset`.
    pub fn line_of(&self, offset: usize) -> usize {
        self.starts.partition_point(|&start| start <= offset)
    }
}

/// What a region's delimiters enclose.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// Comma-separated formulas in parentheses.
    Args,
    /// A function body in braces that is one formula.
    Body,
}

/// A region: the byte offsets of its opening and closing delimiters.
#[derive(Clone, Copy, Debug)]
pub struct Region {
    pub open: usize,
    pub close: usize,
    pub kind: Kind,
}

/// The regions of `file`, whose text is the one `lines` indexes, in the order found: the arguments
/// of the specification attributes and macros, the `requires(..)` and `ensures(..)` of a
/// `block_contract!`, and the one-expression bodies of `predicate` and `logic` functions. A region
/// may enclose another.
pub fn find(file: &syn::File, lines: &LineIndex<'_>, policy: &PathPolicy) -> Vec<Region> {
    let mut finder = RegionFinder {
        lines,
        policy,
        regions: vec![],
    };
    finder.visit_file(file);
    finder.regions
}

struct RegionFinder<'a> {
    lines: &'a LineIndex<'a>,
    policy: &'a PathPolicy,
    regions: Vec<Region>,
}

impl RegionFinder<'_> {
    fn push(&mut self, span: proc_macro2::extra::DelimSpan, kind: Kind) {
        self.regions.push(Region {
            open: self.lines.offset(span.open().start()),
            close: self.lines.offset(span.close().start()),
            kind,
        });
    }

    fn spec_fn(&mut self, attrs: &[syn::Attribute], block: Option<&syn::Block>) {
        if !attrs
            .iter()
            .any(|a| self.policy.names(a.path(), Role::FormattedFn))
        {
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
                if self.policy.names(&list.path, Role::FormattedAttr) {
                    self.push(paren.span, Kind::Args);
                }
            }
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let syn::MacroDelimiter::Paren(paren) = &mac.delimiter else {
            return;
        };
        if self.policy.names(&mac.path, Role::FormattedMacro) {
            self.push(paren.span, Kind::Args);
        } else if self.policy.names(&mac.path, Role::BlockContractMacro) {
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
mod tests {
    use super::*;

    fn spans(src: &str, policy: impl FnOnce(&syn::File) -> PathPolicy) -> Vec<String> {
        let file = syn::parse_file(src).unwrap();
        let policy = policy(&file);
        let lines = LineIndex::new(src);
        find(&file, &lines, &policy)
            .iter()
            .map(|r| src[r.open..=r.close].to_owned())
            .collect()
    }

    const SOURCE: &str = "use thrust_macros::ghost;
#[thrust_macros::requires(a ==> b)]
#[ensures(c)]
fn f() { ghost!(d); thrust_macros::assume!(e); invariant!(g); }
#[thrust_macros::predicate]
fn p() -> bool { x && y }";

    #[test]
    fn import_aware_takes_a_bare_name_only_where_imported() {
        let found = spans(SOURCE, |file| PathPolicy::ImportAware(Imported::of(file)));
        assert_eq!(found, ["(a ==> b)", "(d)", "(e)", "{ x && y }"]);
    }

    #[test]
    fn last_segment_takes_every_bare_name() {
        let found = spans(SOURCE, |_| PathPolicy::LastSegment);
        assert_eq!(
            found,
            ["(a ==> b)", "(c)", "(d)", "(e)", "(g)", "{ x && y }"]
        );
    }
}
