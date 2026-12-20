//! The names of the specification attributes and macros, each with the roles it plays.
//!
//! A name is matched by its last path segment unless a caller says otherwise: `use
//! thrust_macros::invariant;` writes it bare.

/// A question a component asks about a name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Role {
    /// A macro whose formula `context` rewrites against the host's generics.
    FormulaMacro,
    /// A macro that may open the body of a `for` loop.
    LoopInvariantMacro,
    /// The macro whose call is hoisted out of its function, and whose `requires(..)` and
    /// `ensures(..)` arguments the formatter formats.
    BlockContractMacro,
    /// An attribute that states a function's contract, which `context` redirects to the method's
    /// impl.
    ClauseAttr,
    /// An attribute of a specification besides those that state a contract, which the loader reads
    /// as a reason for `context` on a method.
    ItemSpecAttr,
    /// An attribute whose arguments the formatter formats as a formula.
    FormattedAttr,
    /// A macro whose arguments the formatter formats as a formula. The formatter has `use_lemma`
    /// (whose arguments are formulas) and not `choose` and `closure`; no reason for the omission is
    /// recorded, so the membership stays as the formatter had it.
    FormattedMacro,
    /// A function attribute whose one-expression body the formatter formats as a formula.
    FormattedFn,
}

const TABLE: &[(&str, &[Role])] = &[
    (
        "invariant",
        &[
            Role::FormulaMacro,
            Role::LoopInvariantMacro,
            Role::FormattedMacro,
        ],
    ),
    (
        "partial_invariant",
        &[
            Role::FormulaMacro,
            Role::LoopInvariantMacro,
            Role::FormattedMacro,
        ],
    ),
    ("proof_assert", &[Role::FormulaMacro, Role::FormattedMacro]),
    ("assume", &[Role::FormulaMacro, Role::FormattedMacro]),
    ("ghost", &[Role::FormulaMacro, Role::FormattedMacro]),
    ("choose", &[Role::FormulaMacro]),
    ("closure", &[Role::FormulaMacro]),
    ("use_lemma", &[Role::FormattedMacro]),
    ("block_contract", &[Role::BlockContractMacro]),
    ("requires", &[Role::ClauseAttr, Role::FormattedAttr]),
    ("ensures", &[Role::ClauseAttr, Role::FormattedAttr]),
    ("_requires_ensures", &[Role::ClauseAttr]),
    ("variant", &[Role::ItemSpecAttr, Role::FormattedAttr]),
    ("law", &[Role::ItemSpecAttr]),
    ("lemma", &[Role::ItemSpecAttr]),
    ("predicate", &[Role::ItemSpecAttr, Role::FormattedFn]),
    ("logic", &[Role::ItemSpecAttr, Role::FormattedFn]),
];

/// The attributes that give a closure expression a clause, by the name they are written with and
/// the clause of `closure!` they stand for (`hist_inv` is the name of a function-like macro, so
/// its attribute is `closure_hist_inv`).
pub const CLOSURE_CLAUSE_ATTRS: [(&str, &str); 4] = [
    ("requires", "requires"),
    ("ensures", "ensures"),
    ("captures", "captures"),
    ("closure_hist_inv", "hist_inv"),
];

/// Whether `name` plays `role`.
pub fn has_role(name: &str, role: Role) -> bool {
    TABLE
        .iter()
        .any(|(entry, roles)| *entry == name && roles.contains(&role))
}

/// The names that play `role`, in table order.
pub fn with_role(role: Role) -> impl Iterator<Item = &'static str> {
    TABLE
        .iter()
        .filter(move |(_, roles)| roles.contains(&role))
        .map(|(name, _)| *name)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(role: Role) -> Vec<&'static str> {
        with_role(role).collect()
    }

    #[test]
    fn roles_have_the_members_the_lists_had() {
        let formula = names(Role::FormulaMacro);
        assert_eq!(
            formula,
            [
                "invariant",
                "partial_invariant",
                "proof_assert",
                "assume",
                "ghost",
                "choose",
                "closure"
            ]
        );
        assert_eq!(
            names(Role::LoopInvariantMacro),
            ["invariant", "partial_invariant"]
        );
        assert_eq!(names(Role::BlockContractMacro), ["block_contract"]);
        assert_eq!(
            names(Role::ClauseAttr),
            ["requires", "ensures", "_requires_ensures"]
        );
        assert_eq!(
            names(Role::ItemSpecAttr),
            ["variant", "law", "lemma", "predicate", "logic"]
        );
        assert_eq!(
            names(Role::FormattedAttr),
            ["requires", "ensures", "variant"]
        );
        assert_eq!(
            names(Role::FormattedMacro),
            [
                "invariant",
                "partial_invariant",
                "proof_assert",
                "assume",
                "ghost",
                "use_lemma"
            ]
        );
        assert_eq!(names(Role::FormattedFn), ["predicate", "logic"]);
    }

    #[test]
    fn a_name_is_listed_once() {
        for (i, (name, _)) in TABLE.iter().enumerate() {
            assert!(TABLE[..i].iter().all(|(other, _)| other != name), "{name}");
        }
    }

    #[test]
    fn closure_clause_attrs_are_the_ones_a_closure_reads() {
        let written: Vec<_> = CLOSURE_CLAUSE_ATTRS.iter().map(|(name, _)| *name).collect();
        assert_eq!(
            written,
            ["requires", "ensures", "captures", "closure_hist_inv"]
        );
    }
}
