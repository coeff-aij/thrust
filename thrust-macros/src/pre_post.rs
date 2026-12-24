use proc_macro2::TokenStream;
use syn::parse::Parser as _;
use syn::punctuated::Punctuated;

/// Builds a tuple expression from a call's argument list, for the closure precondition/postcondition
/// marker functions in `thrust_models::model`. An empty list becomes `()`; otherwise a trailing
/// comma makes a single argument a one-element tuple (`(x,)`).
fn call_args_tuple(args: &Punctuated<syn::Expr, syn::Token![,]>) -> TokenStream {
    if args.is_empty() {
        quote::quote!(())
    } else {
        let args = args.iter();
        quote::quote!((#(#args),*,))
    }
}

pub fn expand_pre(input: TokenStream) -> syn::Result<TokenStream> {
    let call = syn::parse2::<syn::ExprCall>(input)?;
    let func = &*call.func;
    let args = call_args_tuple(&call.args);
    Ok(quote::quote!(crate::thrust_models::model::closure_precondition(#func, #args)))
}

pub fn expand_post(input: TokenStream) -> syn::Result<TokenStream> {
    let exprs = parse_exprs(input)?;
    let [call_expr, result] = exprs.as_slice() else {
        return Err(syn::Error::new(
            proc_macro2::Span::call_site(),
            "post! expects `post!(f(args), result)`",
        ));
    };
    let syn::Expr::Call(call) = call_expr else {
        return Err(syn::Error::new_spanned(
            call_expr,
            "post! expects a call expression as its first argument, e.g. `post!(f(x), r)`",
        ));
    };
    let func = &*call.func;
    let args = call_args_tuple(&call.args);
    Ok(quote::quote!(crate::thrust_models::model::closure_postcondition(#func, #args, #result)))
}

pub fn expand_hist_inv(input: TokenStream) -> syn::Result<TokenStream> {
    let exprs = parse_exprs(input)?;
    let [from, to] = exprs.as_slice() else {
        return Err(syn::Error::new(
            proc_macro2::Span::call_site(),
            "hist_inv! expects `hist_inv!(f, g)`",
        ));
    };
    Ok(quote::quote!(crate::thrust_models::model::closure_hist_inv(#from, #to)))
}

fn parse_exprs(input: TokenStream) -> syn::Result<Vec<syn::Expr>> {
    let exprs = Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated.parse2(input)?;
    Ok(exprs.into_iter().collect())
}
