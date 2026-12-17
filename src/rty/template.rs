//! "Template" refinement types with unknown predicates to be inferred.
//!
//! A [`Template`] is used to generate a [`RefinedType`] with a refinement consisting of a
//! single atom with a fresh predicate variable. The unknown predicate can carry dependencies,
//! which are the arguments to the predicate. When Thrust infers refinement types, it
//! first generates template refinement types with unknown refinements, and then
//! generates constraints on the predicate variables in these templates.

use std::collections::BTreeMap;

use crate::chc;

use super::{RefinedType, RefinedTypeVar, Type};

/// A template of a refinement type.
///
/// This is a refinement type in the form of `{ T | P(x1, ..., xn) }` where `P` is a
/// predicate variable, `T` is a type, and `x1, ..., xn` are the dependencies. The predicate
/// variable is actually allocated when [`Template::into_refined_type`] is called.
#[derive(Debug, Clone)]
pub struct Template<FV> {
    pred_sig: chc::PredSig,
    atom_args: Vec<chc::Term<RefinedTypeVar<FV>>>,
    /// What each argument holds, as the scope describes it, if it does.
    arg_descriptions: Vec<Option<chc::debug::ErasedVar>>,
    ty: Type<FV>,
}

impl<FV> Template<FV>
where
    FV: chc::Var,
{
    /// Allocates the predicate variable by `pred_var_generator`, given its signature and, for each
    /// of its arguments, what the scope describes it as, or else the variable it is.
    pub fn into_refined_type<F>(self, pred_var_generator: F) -> RefinedType<FV>
    where
        F: FnOnce(chc::PredSig, Vec<Option<chc::debug::ErasedVar>>) -> chc::PredVarId,
    {
        let args = self
            .atom_args
            .iter()
            .zip(self.arg_descriptions)
            .map(|(arg, described)| match arg {
                chc::Term::Var(v) => described.or_else(|| Some(chc::debug::ErasedVar::new(*v))),
                chc::Term::Null
                | chc::Term::ForallDefault(..)
                | chc::Term::Bool(..)
                | chc::Term::Int(..)
                | chc::Term::String(..)
                | chc::Term::Box(..)
                | chc::Term::Mut(..)
                | chc::Term::BoxCurrent(..)
                | chc::Term::MutCurrent(..)
                | chc::Term::MutFinal(..)
                | chc::Term::App(..)
                | chc::Term::ArrayEmpty(..)
                | chc::Term::SeqEmpty(..)
                | chc::Term::Tuple(..)
                | chc::Term::TupleProj(..)
                | chc::Term::DatatypeCtor(..)
                | chc::Term::DatatypeDiscr(..)
                | chc::Term::DatatypeSelector(..)
                | chc::Term::UserDefinedFn(..)
                | chc::Term::ForallFn(..)
                | chc::Term::IntToBitVec { .. }
                | chc::Term::UserQuantifiedVar(..)
                | chc::Term::ArrayLambda(..) => None,
            })
            .collect();
        let pred_var = pred_var_generator(self.pred_sig, args);
        RefinedType::new(
            self.ty,
            chc::Atom::new(pred_var.into(), self.atom_args).into(),
        )
    }
}

/// A builder for a [`Template`].
///
/// Note that we have a convenient mechanism in the [`crate::refine`] module
/// to prepare a [`TemplateBuilder`] with variables in scope, and we usually don't
/// construct a [`TemplateBuilder`] directly.
#[derive(Debug, Clone)]
pub struct TemplateBuilder<FV> {
    dependencies: BTreeMap<RefinedTypeVar<FV>, chc::Sort>,
    descriptions: BTreeMap<RefinedTypeVar<FV>, chc::debug::ErasedVar>,
}

impl<FV> Default for TemplateBuilder<FV> {
    fn default() -> Self {
        TemplateBuilder {
            dependencies: Default::default(),
            descriptions: Default::default(),
        }
    }
}

impl<FV> TemplateBuilder<FV>
where
    FV: chc::Var,
{
    pub fn add_dependency(&mut self, v: FV, sort: chc::Sort) {
        self.dependencies.insert(RefinedTypeVar::Free(v), sort);
    }

    /// Adds `v` as a dependency, described as `described` (what it holds, for the report).
    pub fn add_described_dependency(
        &mut self,
        v: FV,
        sort: chc::Sort,
        described: chc::debug::ErasedVar,
    ) {
        self.descriptions.insert(RefinedTypeVar::Free(v), described);
        self.add_dependency(v, sort);
    }

    pub fn build(mut self, ty: Type<FV>) -> Template<FV> {
        self.dependencies
            .insert(RefinedTypeVar::Value, ty.to_sort());
        let mut atom_args = Vec::new();
        let mut arg_descriptions = Vec::new();
        let mut pred_sig = chc::PredSig::new();
        for (v, sort) in self.dependencies.into_iter() {
            if sort.is_singleton() {
                continue;
            }
            arg_descriptions.push(self.descriptions.remove(&v));
            atom_args.push(chc::Term::Var(v));
            pred_sig.push(sort);
        }
        Template {
            pred_sig,
            atom_args,
            arg_descriptions,
            ty,
        }
    }
}
