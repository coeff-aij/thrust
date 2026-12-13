use std::collections::HashSet;

use proc_macro2::TokenStream as TokenStream2;
use quote::{quote, ToTokens as _};
use syn::spanned::Spanned as _;
use syn::visit::Visit as _;

use crate::fn_outer_item::FnOuterItem;

#[derive(Debug, Clone)]
pub struct FormulaFnTypeLowering<'a> {
    sig: &'a syn::Signature,
    outer_context: Option<&'a FnOuterItem>,
    closure_type_params: HashSet<syn::Ident>,
}

impl<'a> FormulaFnTypeLowering<'a> {
    pub fn new(sig: &'a syn::Signature) -> Self {
        let mut closure_type_params = Default::default();
        collect_closure_type_params(&sig.generics, &mut closure_type_params);
        Self {
            sig,
            outer_context: None,
            closure_type_params,
        }
    }

    pub fn with_outer_context(sig: &'a syn::Signature, outer_context: &'a FnOuterItem) -> Self {
        let mut closure_type_params = Default::default();
        collect_closure_type_params(&sig.generics, &mut closure_type_params);
        collect_closure_type_params(outer_context.generics(), &mut closure_type_params);
        Self {
            sig,
            outer_context: Some(outer_context),
            closure_type_params,
        }
    }

    /// Treats the type parameters `params` as closure types, as an `Fn` bound does.
    pub fn add_closure_type_params(&mut self, params: impl IntoIterator<Item = syn::Ident>) {
        self.closure_type_params.extend(params);
    }

    /// Maps each function parameter `x: T` to `x: <T as crate::thrust_models::Model>::Ty`.
    ///
    /// Closure/function type parameters are first rewritten to
    /// `crate::thrust_models::model::Closure<F>`, including when nested in references such as
    /// `&mut F`, so specifications can refer to the modeled closure environment while marker
    /// functions can still recover the instantiated closure definition from `F`.
    pub fn lower_params<'ast, I>(&self, args: I) -> TokenStream2
    where
        I: IntoIterator<Item = &'ast syn::FnArg>,
    {
        let mut model_inputs: Vec<syn::FnArg> = Vec::new();
        for arg in args {
            match arg {
                syn::FnArg::Receiver(receiver) => {
                    let ty = crate::receiver_type(receiver);
                    model_inputs
                        .push(syn::parse_quote!(self_: <#ty as crate::thrust_models::Model>::Ty));
                }
                syn::FnArg::Typed(pt) if is_str_ref(&pt.ty) => {
                    let attrs = &pt.attrs;
                    let pat = &pt.pat;
                    model_inputs.push(syn::parse_quote!(
                        #(#attrs)* #pat: crate::thrust_models::model::NoModel
                    ));
                }
                syn::FnArg::Typed(pt) => {
                    let attrs = &pt.attrs;
                    let pat = &pt.pat;
                    let ty = lower_trait_objects(&pt.ty);
                    let lowered_ty = self.lower_closure_type_params_in_ty(&ty);
                    model_inputs.push(syn::parse_quote!(
                        #(#attrs)* #pat: <#lowered_ty as crate::thrust_models::Model>::Ty
                    ));
                }
            }
        }
        quote!(#(#model_inputs),*)
    }

    pub fn lower_return_type(&self, ret: &syn::ReturnType) -> syn::Type {
        match ret {
            syn::ReturnType::Default => syn::parse_quote!(<() as crate::thrust_models::Model>::Ty),
            // A function that does not return has no result for a formula to name; `!` is not a
            // stable type outside a return position, so its formulas bind `result` at `()`.
            syn::ReturnType::Type(_, ty) if matches!(**ty, syn::Type::Never(_)) => {
                syn::parse_quote!(<() as crate::thrust_models::Model>::Ty)
            }
            syn::ReturnType::Type(_, ty) => {
                let lowered_ty = self.lower_closure_type_params_in_ty(&lower_trait_objects(ty));
                syn::parse_quote!(<#lowered_ty as crate::thrust_models::Model>::Ty)
            }
        }
    }

    pub fn model_where_predicates_for(&self, param: &syn::Ident) -> Vec<syn::WherePredicate> {
        if self.closure_type_params.contains(param) {
            Vec::new()
        } else {
            model_predicates(param).to_vec()
        }
    }

    /// `T: Model` predicates for every type param
    /// in scope for `sig` (its own, plus the outer `impl`/`trait`'s and, for a
    /// trait, `Self`) that does not carry an `Fn`/`FnOnce`/`FnMut` bound, plus the
    /// same for any generic associated-type projection appearing in `sig` and,
    /// in a trait, for every associated type (`Self::Item`) it declares.
    pub fn model_where_predicates(&self) -> Vec<syn::WherePredicate> {
        let mut generic_type_params: Vec<syn::Ident> = Vec::new();
        for param in &self.sig.generics.params {
            let syn::GenericParam::Type(tp) = param else {
                continue;
            };
            generic_type_params.push(tp.ident.clone());
        }
        if let Some(outer_context) = &self.outer_context {
            for param in &outer_context.generics().params {
                let syn::GenericParam::Type(tp) = param else {
                    continue;
                };
                generic_type_params.push(tp.ident.clone());
            }
            if let FnOuterItem::ItemTrait(item_trait) = outer_context {
                if !has_fn_bound(item_trait.supertraits.iter()) {
                    generic_type_params.push(quote::format_ident!("Self"));
                }
            }
        }
        generic_type_params.retain(|p| !self.closure_type_params.contains(p));

        let mut predicates: Vec<syn::WherePredicate> = Vec::new();
        for param in &generic_type_params {
            predicates.extend(model_predicates(param));
        }

        struct Visitor {
            generic_type_params: Vec<syn::Ident>,
            generic_paths: Vec<syn::TypePath>,
        }

        impl syn::visit::Visit<'_> for Visitor {
            fn visit_type_path(&mut self, tp: &syn::TypePath) {
                // `<T as Model>::Ty` is already a model type, which needs no model of its own.
                if tp.qself.is_some() && is_model_ty_projection(&tp.path) {
                    syn::visit::visit_type_path(self, tp);
                    return;
                }
                for param in &self.generic_type_params {
                    if let Some(qself) = &tp.qself {
                        let param_ty: syn::Type = syn::parse_quote!(#param);
                        if *qself.ty == param_ty {
                            self.generic_paths.push(tp.clone());
                        }
                    }
                    if tp.path.segments.len() > 1
                        && &tp.path.segments.first().unwrap().ident == param
                        && tp.qself.is_none()
                    {
                        self.generic_paths.push(tp.clone());
                    }
                }
                syn::visit::visit_type_path(self, tp);
            }
        }

        let mut visitor = Visitor {
            generic_type_params,
            generic_paths: Vec::new(),
        };
        for arg in &self.sig.inputs {
            visitor.visit_fn_arg(arg);
        }
        visitor.visit_return_type(&self.sig.output);
        for tp in visitor.generic_paths {
            predicates.extend(model_predicates(&tp));
        }

        // Only a trait declares the bounds on its associated types; a trait impl's
        // method inherits them. Spelling them again on the impl side is not
        // neutral: there `Self::Item` normalizes to the impl's concrete type, and
        // the trait's `Self::Item: Model` bound lands in the impl's environment as
        // a where-clause on that concrete type. The where-clause shadows its
        // `Model` impl, so `<Concrete as Model>::Ty` stays rigid on the impl
        // method while the trait method's copy of the bound normalizes through
        // the impl, and rustc rejects the impl method's bound as stricter (E0276)
        // whenever the two differ, e.g. `Item = &'a mut T` or `Item = Box<T>`.
        if let Some(FnOuterItem::ItemTrait(item_trait)) = &self.outer_context {
            for item in &item_trait.items {
                // TODO: handle generic associated types. We only emit bounds for a
                // bare `Self::Assoc` projection, so a GAT (`type Item<U>;`) is skipped
                // to avoid fabricating an ill-formed `Self::Item: Model` bound (E0107).
                let syn::TraitItem::Type(ty) = item else {
                    continue;
                };
                if !ty.generics.params.is_empty() {
                    continue;
                }
                let assoc = &ty.ident;
                let projection = quote!(Self::#assoc);
                predicates.extend(model_predicates(&projection));
            }
        }

        // Distinct predicates only: signature scanning and the associated-type
        // enumeration above can both yield the same `Self::Item` bound.
        let mut seen = HashSet::new();
        predicates.retain(|pred| seen.insert(pred.to_token_stream().to_string()));

        predicates
    }

    /// `P::Assoc: Model` for each associated-type projection of a type parameter of the host
    /// (`I::Item`, `<I as Iterator>::Item`) in `projections`, the types a spec macro of the body
    /// names. A projection is skipped when a bound of the host fixes it with an equality
    /// (`I: Iterator<Item = &'a T>`): the predicate would shadow the `Model` impl of the concrete
    /// type, and `<&'a T as Model>::Ty` would stop normalizing. One the host's where clause
    /// already bounds, or `existing` has, is skipped too.
    ///
    /// Limits: an equality a supertrait of a bound fixes (`trait T: Iterator<Item = u32>`) is not
    /// seen, and a bound is matched by the associated type's name, whatever the trait; only
    /// two-segment paths and `<P as Trait>::Assoc` are projections, so a longer path or one with
    /// generic arguments (a GAT) is left alone.
    pub fn model_where_predicates_for_projections(
        &self,
        projections: &[syn::TypePath],
        existing: &[syn::WherePredicate],
    ) -> Vec<syn::WherePredicate> {
        let host_generics = self.host_generics();
        let params = self.host_type_params(&host_generics);
        let mut stated = stated_predicates(&host_generics, existing);

        let mut predicates = Vec::new();
        for projection in projections {
            let Some((param, assoc)) = host_projection(projection, &params) else {
                continue;
            };
            if host_generics
                .iter()
                .any(|generics| bound_fixes_assoc(generics, param, assoc))
            {
                continue;
            }
            let [predicate] = model_predicates(projection);
            if stated.insert(predicate.to_token_stream().to_string()) {
                predicates.push(predicate);
            }
        }
        predicates
    }

    /// The generics of the host: the function's and, in an impl or a trait, the outer item's.
    fn host_generics(&self) -> Vec<&'a syn::Generics> {
        let mut host_generics = vec![&self.sig.generics];
        if let Some(outer_context) = self.outer_context {
            host_generics.push(outer_context.generics());
        }
        host_generics
    }

    /// The type parameters of `host_generics` that are not closure types.
    fn host_type_params<'g>(&self, host_generics: &[&'g syn::Generics]) -> Vec<&'g syn::Ident> {
        host_generics
            .iter()
            .flat_map(|generics| generics.type_params().map(|tp| &tp.ident))
            .filter(|param| !self.closure_type_params.contains(*param))
            .collect()
    }

    fn lower_closure_type_params_in_ty(&self, ty: &syn::Type) -> syn::Type {
        match ty {
            syn::Type::Path(tp)
                if tp.qself.is_none()
                    && tp
                        .path
                        .get_ident()
                        .is_some_and(|ident| self.closure_type_params.contains(ident)) =>
            {
                syn::parse_quote!(crate::thrust_models::model::Closure<#ty>)
            }
            syn::Type::Reference(tr) => {
                let mut tr = tr.clone();
                tr.elem = Box::new(self.lower_closure_type_params_in_ty(&tr.elem));
                syn::Type::Reference(tr)
            }
            syn::Type::Tuple(tt) => {
                let mut tt = tt.clone();
                tt.elems = tt
                    .elems
                    .iter()
                    .map(|elem| self.lower_closure_type_params_in_ty(elem))
                    .collect();
                syn::Type::Tuple(tt)
            }
            // Any other type's `Model` impl says how it models a closure argument (`Map<I, F>` as
            // `Closure<F>`), as it does for `self`, so the argument is left as written there.
            syn::Type::Path(tp) if is_spec_wrapper(&tp.path) => {
                let mut tp = tp.clone();
                for segment in &mut tp.path.segments {
                    if let syn::PathArguments::AngleBracketed(args) = &mut segment.arguments {
                        for arg in &mut args.args {
                            if let syn::GenericArgument::Type(elem) = arg {
                                *elem = self.lower_closure_type_params_in_ty(elem);
                            }
                        }
                    }
                }
                syn::Type::Path(tp)
            }
            // TODO: support more types including ADT
            _ => ty.clone(),
        }
    }
}

/// `ty` with each trait object (`dyn Tr`) replaced by `thrust_models::model::Dyn`, the opaque
/// model all trait objects share, so that a contract over `&dyn Tr` needs no `Model` impl for it.
/// The replacement has the span of the `dyn Tr` it replaces, so that a diagnostic can print the
/// type as written.
fn lower_trait_objects(ty: &syn::Type) -> syn::Type {
    struct Lower;
    impl syn::visit_mut::VisitMut for Lower {
        fn visit_type_mut(&mut self, ty: &mut syn::Type) {
            if matches!(ty, syn::Type::TraitObject(_)) {
                *ty = syn::parse_quote_spanned!(ty.span()=> crate::thrust_models::model::Dyn);
                return;
            }
            syn::visit_mut::visit_type_mut(self, ty);
        }
    }
    let mut ty = ty.clone();
    syn::visit_mut::VisitMut::visit_type_mut(&mut Lower, &mut ty);
    ty
}

/// The specification types, whose arguments are models (`Seq`, `Mut`) or are read through their
/// models (`Ghost`, `FnParam`), so that a closure argument stands for its `Closure` model.
fn is_spec_wrapper(path: &syn::Path) -> bool {
    path.segments.last().is_some_and(|s| {
        matches!(
            s.ident.to_string().as_str(),
            "FnParam" | "Ghost" | "Seq" | "Mut"
        )
    })
}

fn is_model_ty_projection(path: &syn::Path) -> bool {
    let mut idents = path.segments.iter().rev().map(|s| s.ident.to_string());
    idents.next().as_deref() == Some("Ty") && idents.next().as_deref() == Some("Model")
}

fn has_fn_bound<'a>(bounds: impl IntoIterator<Item = &'a syn::TypeParamBound>) -> bool {
    bounds.into_iter().any(|b| {
        let syn::TypeParamBound::Trait(tb) = b else {
            return false;
        };
        tb.path
            .segments
            .last()
            .is_some_and(|s| matches!(s.ident.to_string().as_str(), "Fn" | "FnOnce" | "FnMut"))
    })
}

fn collect_closure_type_params(generics: &syn::Generics, result: &mut HashSet<syn::Ident>) {
    for param in &generics.params {
        let syn::GenericParam::Type(tp) = param else {
            continue;
        };
        if has_fn_bound(&tp.bounds) {
            result.insert(tp.ident.clone());
        }
    }
    if let Some(where_clause) = &generics.where_clause {
        for pred in &where_clause.predicates {
            let syn::WherePredicate::Type(pt) = pred else {
                continue;
            };
            let syn::Type::Path(tp) = &pt.bounded_ty else {
                continue;
            };
            if let Some(ident) = tp.path.get_ident() {
                if has_fn_bound(&pt.bounds) {
                    result.insert(ident.clone());
                }
            }
        }
    }
}

/// `<T as Model>::Ty: PartialEq` for each `T: Model` of `predicates`.
pub fn model_partial_eq_predicates(predicates: &[syn::WherePredicate]) -> Vec<syn::WherePredicate> {
    predicates
        .iter()
        .filter_map(|pred| {
            let syn::WherePredicate::Type(pt) = pred else {
                return None;
            };
            let ty = &pt.bounded_ty;
            Some(syn::parse_quote!(<#ty as crate::thrust_models::Model>::Ty: PartialEq))
        })
        .collect()
}

fn model_predicates(ty: &impl quote::ToTokens) -> [syn::WherePredicate; 1] {
    [syn::parse_quote!(#ty: crate::thrust_models::Model)]
}

/// Whether `ty` is `&str` (any lifetime), which has no model: a specification sees such a
/// parameter as `thrust_models::model::NoModel`.
fn is_str_ref(ty: &syn::Type) -> bool {
    let syn::Type::Reference(reference) = ty else {
        return false;
    };
    reference.mutability.is_none()
        && matches!(&*reference.elem, syn::Type::Path(path) if path.qself.is_none() && path.path.is_ident("str"))
}

/// The where predicates already written on the host, and `existing`, as token strings.
fn stated_predicates(
    host_generics: &[&syn::Generics],
    existing: &[syn::WherePredicate],
) -> HashSet<String> {
    let host = host_generics
        .iter()
        .filter_map(|generics| generics.where_clause.as_ref())
        .flat_map(|where_clause| &where_clause.predicates);
    existing
        .iter()
        .chain(host)
        .map(|pred| pred.to_token_stream().to_string())
        .collect()
}

/// The type parameter and the associated type of `projection` (`P::Assoc` or
/// `<P as Trait>::Assoc`) when `P` is one of `params`. `<P as Model>::Ty` is a model type, which
/// needs no model of its own. A path of other than two segments (`P::Assoc::More`, one with
/// generic arguments) is not taken for a projection.
fn host_projection<'a>(
    projection: &'a syn::TypePath,
    params: &[&syn::Ident],
) -> Option<(&'a syn::Ident, &'a syn::Ident)> {
    if projection.qself.is_some() && is_model_ty_projection(&projection.path) {
        return None;
    }
    let assoc = &projection.path.segments.last()?.ident;
    let param = match &projection.qself {
        Some(qself) => match &*qself.ty {
            syn::Type::Path(tp) if tp.qself.is_none() => tp.path.get_ident()?,
            _ => return None,
        },
        None if projection.path.segments.len() == 2 => &projection.path.segments.first()?.ident,
        None => return None,
    };
    params.contains(&param).then_some((param, assoc))
}

/// Whether a bound of `param` in `generics` (inline or in the where clause) gives `assoc` a
/// definition, as `Iterator<Item = X>` does. The bound is matched by the name of the associated
/// type, whatever the trait; a supertrait of the bound that fixes it is not followed.
fn bound_fixes_assoc(generics: &syn::Generics, param: &syn::Ident, assoc: &syn::Ident) -> bool {
    let inline = generics
        .type_params()
        .filter(|tp| &tp.ident == param)
        .map(|tp| &tp.bounds);
    let in_where = generics
        .where_clause
        .iter()
        .flat_map(|where_clause| &where_clause.predicates)
        .filter_map(|pred| match pred {
            syn::WherePredicate::Type(pt) => match &pt.bounded_ty {
                syn::Type::Path(tp) if tp.path.is_ident(param) => Some(&pt.bounds),
                _ => None,
            },
            _ => None,
        });
    inline.chain(in_where).flatten().any(|bound| {
        let syn::TypeParamBound::Trait(tb) = bound else {
            return false;
        };
        tb.path.segments.iter().any(|segment| {
            let syn::PathArguments::AngleBracketed(args) = &segment.arguments else {
                return false;
            };
            args.args.iter().any(|arg| {
                matches!(arg, syn::GenericArgument::AssocType(binding) if &binding.ident == assoc)
            })
        })
    })
}

/// The type paths written in `tokens`, a spec macro's argument parsed as an expression (a
/// closure parameter's type, a cast, a turbofish); empty when it does not parse as one. A macro
/// nested in the expression is not entered.
pub fn type_paths_in_tokens(tokens: &TokenStream2) -> Vec<syn::TypePath> {
    struct Collect(Vec<syn::TypePath>);
    impl<'ast> syn::visit::Visit<'ast> for Collect {
        fn visit_type_path(&mut self, tp: &'ast syn::TypePath) {
            self.0.push(tp.clone());
            syn::visit::visit_type_path(self, tp);
        }
    }
    let mut collect = Collect(Vec::new());
    if let Ok(expr) = syn::parse2::<syn::Expr>(tokens.clone()) {
        collect.visit_expr(&expr);
    }
    collect.0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ty_path(source: &str) -> syn::TypePath {
        syn::parse_str(source).unwrap()
    }

    fn generics(source: &str) -> syn::Generics {
        let item: syn::ItemFn = syn::parse_str(source).unwrap();
        item.sig.generics
    }

    fn ident(name: &str) -> syn::Ident {
        syn::Ident::new(name, proc_macro2::Span::call_site())
    }

    #[test]
    fn host_projection_takes_the_two_forms() {
        let i = ident("I");
        let params = [&i];
        let short = ty_path("I::Item");
        let qualified = ty_path("<I as Iterator>::Item");
        assert_eq!(host_projection(&short, &params).unwrap().1, "Item");
        assert_eq!(host_projection(&qualified, &params).unwrap().1, "Item");
    }

    #[test]
    fn host_projection_leaves_other_paths_alone() {
        let i = ident("I");
        let params = [&i];
        assert!(host_projection(&ty_path("J::Item"), &params).is_none());
        assert!(host_projection(&ty_path("I"), &params).is_none());
        assert!(host_projection(&ty_path("I::A::B"), &params).is_none());
    }

    #[test]
    fn host_projection_leaves_model_ty_alone() {
        let i = ident("I");
        let params = [&i];
        let model_ty = ty_path("<I as crate::thrust_models::Model>::Ty");
        assert!(host_projection(&model_ty, &params).is_none());
    }

    #[test]
    fn equality_bound_fixes_the_associated_type() {
        let inline = generics("fn f<'a, T, I: Iterator<Item = &'a T>>() {}");
        let in_where = generics("fn f<'a, T, I>() where I: IteratorSpec<Item = &'a T> {}");
        let (i, item, other) = (ident("I"), ident("Item"), ident("Other"));
        assert!(bound_fixes_assoc(&inline, &i, &item));
        assert!(bound_fixes_assoc(&in_where, &i, &item));
        assert!(!bound_fixes_assoc(&inline, &i, &other));
        assert!(!bound_fixes_assoc(&inline, &ident("T"), &item));
    }

    #[test]
    fn bound_without_equality_fixes_nothing() {
        let plain = generics("fn f<I: Iterator>() where I: Clone {}");
        assert!(!bound_fixes_assoc(&plain, &ident("I"), &ident("Item")));
    }

    #[test]
    fn supertrait_equality_is_not_followed() {
        // `trait Tr: Iterator<Item = u32>` is not visible from the host's own bounds.
        let via_trait = generics("fn f<I: Tr>() {}");
        assert!(!bound_fixes_assoc(&via_trait, &ident("I"), &ident("Item")));
    }

    #[test]
    fn type_paths_in_tokens_reads_closure_parameter_types() {
        let tokens: TokenStream2 = quote!(|res: Option<I::Item>| res == None);
        let paths: Vec<String> = type_paths_in_tokens(&tokens)
            .iter()
            .map(|tp| tp.to_token_stream().to_string().replace(' ', ""))
            .collect();
        assert!(paths.contains(&"Option<I::Item>".to_string()));
        assert!(paths.contains(&"I::Item".to_string()));
    }

    #[test]
    fn type_paths_in_tokens_ignores_value_paths_and_unparsable_input() {
        let value: TokenStream2 = quote!(I::inv(iter));
        assert!(type_paths_in_tokens(&value).is_empty());
        let not_an_expression: TokenStream2 = quote!(a, b; c);
        assert!(type_paths_in_tokens(&not_an_expression).is_empty());
    }
}
