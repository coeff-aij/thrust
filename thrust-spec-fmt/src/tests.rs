use super::{format_source, token_texts};

fn format(src: &str) -> String {
    format_source(src).unwrap().text
}

/// Formats `src`, checks that it gives `expected` and that formatting that again changes
/// nothing.
fn assert_formats(src: &str, expected: &str) {
    let once = format(src);
    assert_eq!(once, expected);
    assert_eq!(format(&once), once, "formatting is not idempotent");
}

#[test]
fn breaks_a_long_attribute_at_its_operators() {
    let src = "#[thrust_macros::requires(0 <= first_index_of_the_range && first_index_of_the_range < length_of_the_slice_given ==> slice_is_sorted_up_to(first_index_of_the_range))]\nfn f() {}\n";
    assert_formats(
        src,
        "#[thrust_macros::requires(
    0 <= first_index_of_the_range && first_index_of_the_range < length_of_the_slice_given
    ==> slice_is_sorted_up_to(first_index_of_the_range)
)]
fn f() {}
",
    );
}

#[test]
fn joins_a_short_formula_on_one_line() {
    assert_formats(
        "#[thrust_macros::ensures(result\n    == x\n    + 1)]\nfn f() {}\n",
        "#[thrust_macros::ensures(result == x + 1)]\nfn f() {}\n",
    );
}

#[test]
fn hugs_a_quantifier_and_breaks_before_its_body() {
    let src = "    #[thrust_macros::ensures(forall(|i: Int| 0 <= i && i < s.len() ==> s[i] == old_sequence_value[i] + increment_amount_per_step))]\n    fn f() {}\n";
    assert_formats(
        src,
        "    #[thrust_macros::ensures(forall(|i: Int|
        0 <= i && i < s.len() ==> s[i] == old_sequence_value[i] + increment_amount_per_step))]
    fn f() {}
",
    );
}

#[test]
fn formats_a_macro_and_leaves_the_code_around_it() {
    let src = "fn f(x: i64) {\n    let   y =  x+1 ;\n    thrust_macros::proof_assert!(|x: i64, y: i64|   y ==   x + 1);\n    if x>0 { return  ; }\n}\n";
    assert_formats(
        src,
        "fn f(x: i64) {\n    let   y =  x+1 ;\n    thrust_macros::proof_assert!(|x: i64, y: i64| y == x + 1);\n    if x>0 { return  ; }\n}\n",
    );
}

#[test]
fn formats_a_predicate_body_but_not_its_signature() {
    let src = "#[thrust_macros::predicate]\nfn p(x: i64,   y: i64) -> bool { x <  y }\n";
    assert_formats(
        src,
        "#[thrust_macros::predicate]\nfn p(x: i64,   y: i64) -> bool {\n    x < y\n}\n",
    );
}

#[test]
fn formats_the_contract_of_a_block_contract_but_not_its_block() {
    let src = "fn f(mut a: i64) {\n    thrust_macros::block_contract!(\n        |mut a: i64|\n        requires(a  >=  0),\n        ensures(a  >  old!(a)),\n        {  a  +=  1;  }\n    );\n}\n";
    assert_formats(
        src,
        "fn f(mut a: i64) {\n    thrust_macros::block_contract!(\n        |mut a: i64|\n        requires(a >= 0),\n        ensures(a > old!(a)),\n        {  a  +=  1;  }\n    );\n}\n",
    );
}

#[test]
fn reads_bare_names_only_where_imported() {
    let imported = "use thrust_macros::{requires, ensures};\n#[requires(a  ==  b)]\nfn f() {}\n";
    assert_eq!(
        format(imported),
        "use thrust_macros::{requires, ensures};\n#[requires(a == b)]\nfn f() {}\n"
    );
    let other = "#[requires(a  ==  b)]\nfn f() {}\n";
    assert_eq!(format(other), other);
}

#[test]
fn leaves_other_attributes_and_macros() {
    let src = "#[thrust_macros::param(n: { x: i32 | x  >=  0 })]\n#[cfg(any(  unix ))]\nfn f() { assert!(a  ==  b); }\n";
    assert_eq!(format(src), src);
}

#[test]
fn keeps_a_region_with_a_comment_and_reports_it() {
    let src = "#[thrust_macros::requires(a  ==  b // why\n)]\nfn f() {}\n";
    let formatted = format_source(src).unwrap();
    assert_eq!(formatted.text, src);
    assert_eq!(formatted.kept.len(), 1);
    assert_eq!(formatted.kept[0].line, 1);
}

#[test]
fn keeps_a_form_the_printer_does_not_lay_out() {
    let src =
        "fn f() { thrust_macros::proof_assert!(|x: i64| match x { 0 => true, _ => false }); }\n";
    let formatted = format_source(src).unwrap();
    assert_eq!(formatted.text, src);
    assert_eq!(formatted.kept.len(), 1);
}

#[test]
fn keeps_implications_right_nested_and_parenthesized_as_written() {
    assert_formats(
        "#[thrust_macros::ensures((a  ==> b)  ==>  c ==> d)]\nfn f() {}\n",
        "#[thrust_macros::ensures((a ==> b) ==> c ==> d)]\nfn f() {}\n",
    );
}

#[test]
fn fails_on_a_file_that_does_not_parse() {
    assert!(format_source("fn f( {").is_err());
}

#[test]
fn formats_a_quantified_lemma_use() {
    assert_formats(
        "fn f() {\n    thrust_macros::proof!(forall(|m: usize|  lemma(a,  m)));\n}\n",
        "fn f() {\n    thrust_macros::proof!(forall(|m: usize| lemma(a, m)));\n}\n",
    );
}

#[test]
fn keeps_a_closure_block_body_on_the_header_line() {
    let src = "fn f() {\n    loop {\n        thrust_macros::invariant!(|s: &[usize], n: usize, b: usize, t: usize, high: Vec<usize>| {\n            t <= n && b < n && distinct_below(s, n) && high.len() == cnt_ge(s, t, b)\n        });\n    }\n}\n";
    assert_formats(src, src);
    assert_formats(
        "fn f() {\n    thrust_macros::invariant!(|x: i64|\n    {  x  >=  0 });\n}\n",
        "fn f() {\n    thrust_macros::invariant!(|x: i64| { x >= 0 });\n}\n",
    );
}

#[test]
fn tells_a_split_operator_from_a_joined_one() {
    assert_ne!(token_texts("a == b"), token_texts("a = = b"));
    assert_eq!(token_texts("a==b"), token_texts("a  ==  b"));
    assert_eq!(token_texts("|v: Vec<T>| v"), token_texts("|v: Vec<T>\n| v"));
}

#[test]
fn keeps_crlf_line_ends_and_a_byte_order_mark() {
    assert_formats(
        "\u{feff}#[thrust_macros::requires(a  ==  b)]\r\nfn f() {}\r\n",
        "\u{feff}#[thrust_macros::requires(a == b)]\r\nfn f() {}\r\n",
    );
}

/// Wraps `formula` as a `requires` attribute.
fn attr(formula: &str) -> String {
    format!("#[thrust_macros::requires({formula})]\nfn f() {{}}\n")
}

#[test]
fn keeps_a_bound_pair_on_one_line() {
    let src = attr("first_condition_of_the_chain(x) && 0 <= iteration_counter_value && iteration_counter_value < length_of_the_slice && last_condition_of_the_chain(x)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    first_condition_of_the_chain(x)
    && 0 <= iteration_counter_value && iteration_counter_value < length_of_the_slice
    && last_condition_of_the_chain(x)
)]
fn f() {}
",
    );
}

#[test]
fn reads_a_bound_pair_in_either_order_and_strictness() {
    for pair in [
        "iter.1 >= 0 && iter.1 <= iter.0.len()",
        "x < n && 0 <= x",
        "n > x && x > 0",
    ] {
        let src = attr(&format!(
            "long_condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) && {pair} && long_condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)"
        ));
        let expected = format!(
            "#[thrust_macros::requires(
    long_condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
    && {pair}
    && long_condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)
)]
fn f() {{}}
"
        );
        assert_formats(&src, &expected);
    }
}

#[test]
fn separates_conjuncts_that_bound_different_operands() {
    let src = attr("long_condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) && 0 <= x && y < n && long_condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    long_condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
    && 0 <= x
    && y < n
    && long_condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)
)]
fn f() {}
",
    );
}

#[test]
fn breaks_a_mixed_expression_at_its_loosest_operator() {
    let src = attr("condition_number_one_of_spec(aaaaaaaaaaaaaaaaa) && condition_number_two_of_spec(bbbbbbbbbb) ==> conclusion_of_the_implication(x)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    condition_number_one_of_spec(aaaaaaaaaaaaaaaaa) && condition_number_two_of_spec(bbbbbbbbbb)
    ==> conclusion_of_the_implication(x)
)]
fn f() {}
",
    );
}

#[test]
fn breaks_a_disjunction_before_its_conjunctions() {
    let src = attr("condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) && c1(x) || condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb) && c2(y)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) && c1(x)
    || condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb) && c2(y)
)]
fn f() {}
",
    );
}

#[test]
fn parenthesises_an_operand_that_must_break() {
    let src = attr("condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb) && condition_number_three(cccccccccccccc) ==> conclusion_of_the_implication(x)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    (
        condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
        && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)
        && condition_number_three(cccccccccccccc)
    )
    ==> conclusion_of_the_implication(x)
)]
fn f() {}
",
    );
}

#[test]
fn parenthesises_the_right_operand_after_its_operator() {
    let src = attr("conclusion_of_the_implication(x) ==> condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) || condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb) || condition_number_three(cccccccccccccc)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    conclusion_of_the_implication(x)
    ==> (
        condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
        || condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)
        || condition_number_three(cccccccccccccc)
    )
)]
fn f() {}
",
    );
}

#[test]
fn parenthesises_a_sum_under_a_comparison() {
    let src = attr("first_summand_of_the_sum(aaaaaaaaaaaaaaaaaaaaaa) + second_summand_of_the_sum(bbbbbbbbbbbbbbbbbbbbbb) == third_value_of_the_comparison(ccccccccccccc)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    (
        first_summand_of_the_sum(aaaaaaaaaaaaaaaaaaaaaa)
            + second_summand_of_the_sum(bbbbbbbbbbbbbbbbbbbbbb)
    )
    == third_value_of_the_comparison(ccccccccccccc)
)]
fn f() {}
",
    );
}

#[test]
fn reuses_the_parentheses_of_the_source() {
    let src = attr("(condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)) ==> conclusion(x)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    (
        condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
        && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)
    )
    ==> conclusion(x)
)]
fn f() {}
",
    );
    // Parentheses that are not needed to show the grouping stay as written.
    assert_formats(&attr("(a && b) ==> c"), &attr("(a && b) ==> c"));
}

#[test]
fn adds_no_parentheses_where_the_operand_fits_or_is_not_an_operator_chain() {
    assert_formats(&attr("a && b ==> c"), &attr("a && b ==> c"));
    let src = attr("call_with_a_long_name(argument_number_one_aaaaaaaaaaaaaaaa, argument_number_two_bbbbbbbbbbbbbbbbbbb) && c");
    assert!(
        !format(&src).lines().any(|l| l.trim() == "("),
        "{}",
        format(&src)
    );
}

#[test]
fn the_token_check_accepts_no_other_parentheses() {
    assert_ne!(token_texts("a && b"), token_texts("(a && b)"));
    assert_ne!(token_texts("a && b ==> c"), token_texts("a && (b ==> c)"));
}
