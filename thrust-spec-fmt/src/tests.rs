use super::{format_source, token_texts};
use syn::Expr;

fn format(src: &str) -> String {
    let formatted = format_source(src, true).unwrap();
    assert_no_check_failure(&formatted);
    formatted.text
}

fn assert_no_check_failure(formatted: &super::Formatted) {
    for kept in &formatted.kept {
        assert!(
            !kept.reason.starts_with(super::CHECK_FAILED)
                && !kept.reason.starts_with(super::PRINTER_FAILED),
            "line {}: {}",
            kept.line,
            kept.reason
        );
    }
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
fn formats_a_contract_attribute_on_a_block_contract() {
    let src = "use thrust_macros::ensures;\nfn f(mut a: i64) {\n    #[thrust::trusted]\n    #[ensures(a  >  old!(a))]\n    thrust_macros::block_contract!(|mut a: i64| requires(a  >=  0), {  a  +=  1;  });\n}\n";
    assert_formats(
        src,
        "use thrust_macros::ensures;\nfn f(mut a: i64) {\n    #[thrust::trusted]\n    #[ensures(a > old!(a))]\n    thrust_macros::block_contract!(|mut a: i64| requires(a >= 0), {  a  +=  1;  });\n}\n",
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
    let formatted = format_source(src, true).unwrap();
    assert_eq!(formatted.text, src);
    assert_eq!(formatted.kept.len(), 1);
    assert_eq!(formatted.kept[0].line, 1);
}

#[test]
fn keeps_a_form_the_printer_does_not_lay_out() {
    let src =
        "fn f() { thrust_macros::proof_assert!(|x: i64| match x { 0 => true, _ => false }); }\n";
    let formatted = format_source(src, true).unwrap();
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
    assert!(format_source("fn f( {", true).is_err());
}

#[test]
fn formats_a_quantified_lemma_use() {
    assert_formats(
        "fn f() {\n    thrust_macros::use_lemma!(forall(|m: usize|  lemma(a,  m)));\n}\n",
        "fn f() {\n    thrust_macros::use_lemma!(forall(|m: usize| lemma(a, m)));\n}\n",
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
    (condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
        && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)
        && condition_number_three(cccccccccccccc))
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
    ==> (condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
        || condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)
        || condition_number_three(cccccccccccccc))
)]
fn f() {}
",
    );
}

#[test]
fn parenthesises_a_sum_under_a_comparison_and_hugs_the_parentheses() {
    let src = attr("first_summand_of_the_sum(aaaaaaaaaaaaaaaaaaaaaa) + second_summand_of_the_sum(bbbbbbbbbbbbbbbbbbbbbb) == third_value_of_the_comparison(ccccccccccccc)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    (first_summand_of_the_sum(aaaaaaaaaaaaaaaaaaaaaa)
        + second_summand_of_the_sum(bbbbbbbbbbbbbbbbbbbbbb))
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
    (condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
        && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb))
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

#[test]
fn pairs_bounds_as_the_lint_does_with_the_divergences_stated() {
    let long = "long_condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)";
    let tail = "long_condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)";
    // Redundant parentheses around the shared operand, a cast operand and no constant bound.
    for pair in [
        "0 <= y && (y) < n",
        "0 <= (x as u8) && (x as u8) < n",
        "a <= x && x < b",
    ] {
        let src = attr(&format!("{long} && {pair} && {tail}"));
        let expected = format!(
            "#[thrust_macros::requires(\n    {long}\n    && {pair}\n    && {tail}\n)]\nfn f() {{}}\n"
        );
        assert_formats(&src, &expected);
    }
    // Two lesser sides, or two greater sides, bound nothing in common.
    let src = attr(&format!("{long} && x < a && x < b && {tail}"));
    assert!(
        format(&src).contains("&& x < a\n    && x < b\n"),
        "{}",
        format(&src)
    );
}

#[test]
fn hugs_the_parentheses_under_a_negation() {
    let src = attr("!(condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)) || c(x)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    !(condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
        && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb))
    || c(x)
)]
fn f() {}
",
    );
}

#[test]
fn grouping_markers_must_enclose_an_operand_of_a_looser_operator() {
    use super::{grouping_is_sound, split_markers, Kind};
    let marked = |text: &str, kind| {
        let (plain, pairs) = split_markers(text).unwrap();
        grouping_is_sound(&plain, &pairs, kind)
    };
    // An `&&` chain under `==>`, with the layout's spaces around it.
    assert!(marked("\u{e000}\n a && b\n\u{e001} ==> c", Kind::Args));
    assert!(marked("c ==> \u{e000}a || b\u{e001}", Kind::Body));
    // A call argument, a whole operand of an equal operator, and half of a chain.
    assert!(!marked("f(\u{e000}a && b\u{e001})", Kind::Args));
    assert!(!marked("\u{e000}a && b\u{e001} && c", Kind::Args));
    assert!(!marked("a && \u{e000}b && c\u{e001} ==> d", Kind::Args));
    assert!(!marked("\u{e000}a ==> b\u{e001} && c", Kind::Args));
    // Unbalanced markers.
    assert!(split_markers("\u{e000}a && b").is_err());
    assert!(split_markers("a && b\u{e001}").is_err());
}

#[test]
fn the_precedence_table_agrees_with_the_parser() {
    use super::print::binds_tighter;
    let ops = [
        "||", "&&", "==", "<", "|", "^", "&", "<<", "+", "-", "*", "/", "%", ">>=",
    ];
    for first in ops {
        for second in ops {
            // `>>=` nests to the right at one level, which no other operator does.
            if first == ">>=" && second == ">>=" {
                continue;
            }
            let Ok(syn::Expr::Binary(root)) =
                syn::parse_str::<syn::Expr>(&format!("a {first} b {second} c"))
            else {
                continue;
            };
            // The parser nests `b second c` under `first` exactly where `second` binds tighter.
            let tighter = matches!(&*root.right, syn::Expr::Binary(_));
            let Expr::Binary(second_op) =
                syn::parse_str::<syn::Expr>(&format!("b {second} c")).unwrap()
            else {
                unreachable!()
            };
            let Expr::Binary(first_op) =
                syn::parse_str::<syn::Expr>(&format!("b {first} c")).unwrap()
            else {
                unreachable!()
            };
            assert_eq!(
                binds_tighter(&second_op.op, &first_op.op),
                tighter,
                "{first} then {second}"
            );
        }
    }
}

#[test]
fn fills_a_sum_and_keeps_an_operand_that_breaks_on_its_own_lines() {
    // Operands that fit pack onto a line; the next one starts a line where it does not fit.
    let src = attr("value_of_a_long_name_aaaaaaaa + value_of_a_long_name_bbbbbbbb + value_of_a_long_name_cccccccc + value_of_a_long_name_dddddddd + value_of_a_long_name_eeeeeeeee + value_of_a_long_name_ffff < limit");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    (value_of_a_long_name_aaaaaaaa + value_of_a_long_name_bbbbbbbb + value_of_a_long_name_cccccccc
        + value_of_a_long_name_dddddddd + value_of_a_long_name_eeeeeeeee
        + value_of_a_long_name_ffff)
        < limit
)]
fn f() {}
",
    );
    // An operand that breaks occupies its own lines, and the next one starts a line; `+` and `-`
    // are one chain.
    let src = attr("short_a - weights::weight_at::<LocalIdx>(weight_sequence_of_the_layouts(local_layouts, length), picked_locals, picked_length_of_the_locals) + c + d");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    short_a
        - weights::weight_at::<LocalIdx>(
            weight_sequence_of_the_layouts(local_layouts, length),
            picked_locals,
            picked_length_of_the_locals
        )
        + c + d
)]
fn f() {}
",
    );
}

#[test]
fn overflows_the_last_operand_into_its_brackets() {
    // The head fits and the last operand does not fit on a line of its own.
    let src = attr("x + function_with_a_long_name(argument_number_one_aaaaaaaa, argument_number_two_bbbbbbbbbb, argument_number_three_cccc)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    x + function_with_a_long_name(
        argument_number_one_aaaaaaaa,
        argument_number_two_bbbbbbbbbb,
        argument_number_three_cccc
    )
)]
fn f() {}
",
    );
    // No parentheses are added around such an operand of a looser operator.
    let src = attr("2 * (first_summand_of_the_sum(aaaaaaaaaaaaaaaaaaaaaa) + second_summand_of_the_sum(bbbbbbbbbbbbbbbbbbbbbb) + third_summand_of_the_sum(cccccccccccccc)) + d < b");
    let out = format(&src);
    assert!(out.contains("(2 * (\n"), "{out}");
    assert!(!out.contains("\u{e000}"), "{out}");
    assert_eq!(format(&out), out);
}

#[test]
fn lays_out_the_lemma_requires_of_the_case_study_in_fewer_lines() {
    let src = attr("exists(|b: USize, qa: USize, qi: USize| 3 * (super::weight_total::<FieldIdx, F>(new) - weights::weight_at::<LocalIdx>(super::weight_seq::<F>(*local_layouts, (*local_layouts).len()), *picked, (*picked).len()) + super::weight_total::<LocalIdx, F>(local_layouts) + pow2(qa) + pow2(qi)) + pow2(qa) + pow2(qi) < b)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(exists(|b: USize, qa: USize, qi: USize|
    (3 * (
        super::weight_total::<FieldIdx, F>(new)
            - weights::weight_at::<LocalIdx>(
                super::weight_seq::<F>(*local_layouts, (*local_layouts).len()),
                *picked,
                (*picked).len()
            )
            + super::weight_total::<LocalIdx, F>(local_layouts) + pow2(qa) + pow2(qi)
    )
        + pow2(qa) + pow2(qi))
        < b))]
fn f() {}
",
    );
}

#[test]
fn keeps_one_conjunct_or_comparison_operand_per_line() {
    let src = attr("condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa) && c(x) && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb) && d(y)");
    assert_formats(
        &src,
        "#[thrust_macros::requires(
    condition_number_one_of_the_spec(aaaaaaaaaaaaaaaaa)
    && c(x)
    && condition_number_two_of_the_spec(bbbbbbbbbbbbbbbb)
    && d(y)
)]
fn f() {}
",
    );
}

#[test]
fn stacked_openings_share_one_indent() {
    // `((3 * (` opens three brackets on one line: their lines are indented by four from that
    // line, and the closing bracket of the innermost goes back to its indent.
    let src = "fn f() {\n    #[thrust_macros::requires(\n        qa == C::dl(*calc).aggregate_align.pow2\n        && ((3 * (super::weight_total::<FieldIdx, F>(new) - weights::weight_at::<LocalIdx>(super::weight_seq::<F>(*local_layouts, (*local_layouts).len()), *picked, (*picked).len()) + super::weight_total::<LocalIdx, F>(local_layouts) + pow2(qa) + pow2(qi)) + pow2(qa) + pow2(qi)) < b))]\n    fn g() {}\n}\n";
    assert_formats(
        src,
        "fn f() {
    #[thrust_macros::requires(
        qa == C::dl(*calc).aggregate_align.pow2
        && ((3 * (
            super::weight_total::<FieldIdx, F>(new)
                - weights::weight_at::<LocalIdx>(
                    super::weight_seq::<F>(*local_layouts, (*local_layouts).len()),
                    *picked,
                    (*picked).len()
                )
                + super::weight_total::<LocalIdx, F>(local_layouts) + pow2(qa) + pow2(qi)
        )
            + pow2(qa) + pow2(qi))
            < b)
    )]
    fn g() {}
}
",
    );
}

#[test]
fn keeps_a_region_whose_if_has_an_attribute() {
    let src = attr("#[cfg(x)] if a { b } else { c }");
    for debug_check in [false, true] {
        let formatted = format_source(&src, debug_check).unwrap();
        assert_eq!(formatted.text, src);
        assert_eq!(formatted.kept.len(), 1);
    }
}

#[test]
fn prints_operators_apart_where_the_source_has_them_apart() {
    for src in ["x == & &y", "x == - -z", "x == ! !z", "f(| | true)"] {
        assert_formats(&attr(src), &attr(src));
    }
    assert_formats(
        &attr("x == &&y && g(||true)"),
        &attr("x == &&y && g(|| true)"),
    );
    assert_formats(&attr("x == &  y && - z == 1"), &attr("x == &y && -z == 1"));
}

#[test]
fn lays_out_a_deep_nest_of_brackets_in_linear_time() {
    let depth = 40;
    let mut formula = "v0".to_owned();
    for i in 1..=depth {
        formula = format!("v{i} + ({formula})");
    }
    let src = attr(&format!("x == {formula}"));
    let start = std::time::Instant::now();
    let formatted = format(&src);
    assert!(start.elapsed().as_secs_f64() < 1.0, "{:?}", start.elapsed());
    assert!(formatted.contains("v40"));
}

#[test]
fn an_overflow_inside_a_parenthesised_operand_follows_the_line_it_starts_on() {
    let long = |name: &str| name.repeat(30);
    let (x, y, a, b, c) = (long("x"), long("y"), long("a"), long("b"), long("c"));
    assert_formats(
        &attr(&format!("{x} == {y} - ({a} - {b} - {c})")),
        &format!(
            "#[thrust_macros::requires(
    {x}
        == {y} - (
            {a} - {b}
                - {c}
        )
)]
fn f() {{}}
"
        ),
    );
}

#[test]
fn one_pass_reaches_the_layout_of_the_next() {
    // The operand that holds the break is at a width boundary for some name length.
    for len in 8..=40 {
        let name = |n: &str| n.repeat(len);
        let probe = format!(
            "{0} == ({1} + {2} * {3}) as usize * ({1} | {2} ^ {3} & {0})",
            name("x"),
            name("f"),
            name("s"),
            name("t")
        );
        let once = super::format_pass(&attr(&probe), true).unwrap().0;
        assert_eq!(
            super::format_pass(&once, true).unwrap().0,
            once,
            "length {len}"
        );
    }
    let name = |n: &str| n.repeat(20);
    let src = attr(&format!(
        "{} < {} << {} >> {} + {} * {} % {} / {}",
        name("x"),
        name("a"),
        name("b"),
        name("c"),
        name("d"),
        name("e"),
        name("f"),
        name("y")
    ));
    let once = super::format_pass(&src, true).unwrap().0;
    assert_eq!(super::format_pass(&once, true).unwrap().0, once);
}

fn rust_files_of_the_corpus() -> Vec<std::path::PathBuf> {
    fn collect(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let mut entries: Vec<_> = std::fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                collect(&path, out);
            } else if path.extension().is_some_and(|e| e == "rs") {
                out.push(path);
            }
        }
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("tests");
    let mut files = vec![];
    for dir in ["ui", "rustc_coroutine"] {
        collect(&root.join(dir), &mut files);
    }
    assert!(files.len() > 100, "the corpus is missing: {}", files.len());
    files
}

/// The corpus files syn parses, with their text.
fn corpus_sources() -> Vec<(String, String)> {
    rust_files_of_the_corpus()
        .into_iter()
        .map(|file| {
            (
                file.display().to_string(),
                std::fs::read_to_string(&file).unwrap(),
            )
        })
        .filter(|(_, src)| syn::parse_file(src).is_ok())
        .collect()
}

/// Every Rust file of the ui tests and of the rustc_coroutine case study that syn parses,
/// formatted in memory with the debug check on: formatting succeeds, no region fails a check,
/// formatting the result again changes nothing, and the checks change no output.
#[test]
fn formats_the_test_corpus_soundly_and_idempotently() {
    for (name, src) in corpus_sources() {
        let once = format_source(&src, true).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_no_check_failure(&once);
        assert_eq!(
            format_source(&src, false).unwrap().text,
            once.text,
            "{name}: the checks changed the output"
        );
        let twice = format_source(&once.text, true).unwrap();
        assert!(
            twice.text == once.text,
            "{name}: formatting is not idempotent"
        );
    }
}

/// One pass of the printer reaches the layout the next pass keeps, so the passes of
/// `MAX_PASSES` are only for regions that move one another.
#[test]
fn one_pass_over_the_test_corpus_is_a_fixpoint() {
    for (name, src) in corpus_sources() {
        let once = super::format_pass(&src, true).unwrap().0;
        let twice = super::format_pass(&once, true).unwrap().0;
        assert!(twice == once, "{name}: a second pass changes the layout");
    }
}

#[test]
fn keeps_own_line_comments_before_the_operator_they_stand_before() {
    let expected = "#[thrust_macros::requires(
    first_operand_is_positive > 0
    // Why the second operand is positive.
    // A second line.
    && second_operand_is_positive > 0
)]
fn f() {}
";
    assert_formats(expected, expected);
    assert_formats(
        "#[thrust_macros::requires(first_operand_is_positive > 0
            // Why the second operand is positive.
   // A second line.
        &&   second_operand_is_positive > 0)]
fn f() {}
",
        expected,
    );
}

#[test]
fn keeps_own_line_comments_before_an_argument_and_a_closure_body() {
    let args = "#[thrust_macros::requires(
    // The first.
    a == b,
    // The second.
    c == d
)]
fn f() {}
";
    assert_formats(args, args);
    assert_formats(
        "#[thrust_macros::ensures(forall(|i: Int|
        // Why.
        i >= 0))]
fn f() {}
",
        "#[thrust_macros::ensures(forall(|i: Int|
    // Why.
    i >= 0))]
fn f() {}
",
    );
    let body = "#[thrust_macros::predicate]
fn p(x: i64) -> bool {
    // Why.
    x > 0
}
";
    assert_formats(body, body);
    let branch = "#[thrust_macros::logic]
fn p(x: i64) -> i64 {
    if x > 0 {
        // Why.
        x
    } else {
        0
    }
}
";
    assert_formats(branch, branch);
    let bounds = "#[thrust_macros::requires(
    0 <= x
    // Why the upper bound.
    && x < 10
)]
fn f() {}
";
    assert_formats(bounds, bounds);
}

#[test]
fn keeps_a_region_with_a_comment_the_printer_does_not_place() {
    let kept = |src: &str| {
        let formatted = format_source(src, true).unwrap();
        assert_no_check_failure(&formatted);
        assert_eq!(formatted.text, src);
        assert_eq!(formatted.kept.len(), 1, "{src}");
    };
    // After code on its line, a block comment, a ui annotation, after the last token, inside a
    // filled arithmetic chain, before an operand rather than its operator, and a doc comment.
    kept("#[thrust_macros::requires(a  ==  b // why\n)]\nfn f() {}\n");
    kept("#[thrust_macros::requires(a  ==  b /* why */)]\nfn f() {}\n");
    kept("#[thrust_macros::requires(a  ==  b\n    //~^ ERROR: why\n    && c)]\nfn f() {}\n");
    kept("#[thrust_macros::requires(a  ==  b\n    // why\n)]\nfn f() {}\n");
    kept("#[thrust_macros::requires(a  ==  b\n    // why\n    + c)]\nfn f() {}\n");
    kept("#[thrust_macros::requires(a  ==  b &&\n    // why\n    c)]\nfn f() {}\n");
    kept("#[thrust_macros::requires(a  ==  b\n    /// why\n    && c)]\nfn f() {}\n");
}

#[test]
fn keeps_a_region_whose_lines_an_annotation_counts() {
    let long = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa == bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb \
                && cccccccccccccccccccccccccccccccccccccc >= dddddddddddddddddddddddddddd";
    let trailing = format!("#[thrust_macros::requires({long})] //~ ERROR: why\nfn f() {{}}\n");
    let below = format!("#[thrust_macros::requires({long})]\n//~^ ERROR: why\nfn f() {{}}\n");
    for src in [trailing, below] {
        let formatted = format_source(&src, true).unwrap();
        assert_no_check_failure(&formatted);
        assert_eq!(formatted.text, src);
        assert_eq!(formatted.kept.len(), 1, "{src}");
    }
    // The same number of lines keeps the annotation where it is, so the region is laid out.
    let (src, want) = (
        "#[thrust_macros::requires(a  ==  b)] //~ ERROR: why\nfn f() {}\n",
        "#[thrust_macros::requires(a == b)] //~ ERROR: why\nfn f() {}\n",
    );
    assert_formats(src, want);
}

#[test]
fn formats_a_partial_invariant() {
    assert_formats(
        "fn f() {\n    thrust_macros::partial_invariant!(|x: i64|   x  >=  0);\n}\n",
        "fn f() {\n    thrust_macros::partial_invariant!(|x: i64| x >= 0);\n}\n",
    );
}

#[test]
fn comment_check_tells_a_comment_moved_to_another_token() {
    use super::comments::by_token_index;
    let before = "a\n// c\n&& b";
    assert_eq!(by_token_index(before), by_token_index("a\n\n// c\n&&   b"));
    assert_ne!(by_token_index(before), by_token_index("a\n&&\n// c\nb"));
}

fn implication_at(src: &str, needle: &str) -> Option<String> {
    let found = crate::negated_implications(src).unwrap();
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
    assert_eq!(crate::negated_implications(src).unwrap().len(), 1);
    let src = "#[thrust_macros::requires(!a || !b)]\nfn g() {}\n";
    assert!(crate::negated_implications(src).unwrap().is_empty());
}
