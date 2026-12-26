#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_borrowck;
extern crate rustc_data_structures;
#[cfg(test)]
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_lexer;
extern crate rustc_lint;
extern crate rustc_middle;
extern crate rustc_mir_dataflow;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_target;
extern crate rustc_trait_selection;

// works with MIR
mod analyze;
pub use analyze::annot::check_attribute_names;
pub mod context_inject;

// TODO: remove refine module
mod refine;

// pure logic
mod chc;
mod rty;

// utility
mod pretty;

// user-facing output
mod report;
pub mod spec_style;

pub use analyze::mir_borrowck_skip_formula_fn;
pub use analyze::mir_built_erase_formula_closure;
pub use chc::debug::SpanFieldsLayer;

/// Verifies the crate, reporting what does not hold as errors of the compiler.
pub fn verify_crate(tcx: rustc_middle::ty::TyCtxt<'_>) {
    let mut analyzer = analyze::Analyzer::new(tcx);
    analyzer.register_well_known_defs();
    analyzer.crate_analyzer().run();
    analyzer.solve();
}

/// The file name `std.rs` is parsed under when it is injected into the analyzed crate.
pub const INJECTED_STD_FILE_NAME: &str = "thrust std injected";

/// Whether the analyzed crate enables `specialization` itself. Thrust enables it for the
/// injected `std.rs` otherwise, and then stops at specialization in the crate's own code, which
/// rustc would reject without the feature.
pub static CRATE_ENABLES_SPECIALIZATION: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// The `THRUST_` environment variables a run of Thrust reads, which decide its result. The driver
/// records them in the crate's dep-info, so that cargo checks a crate again when one of them
/// changes.
pub const ENV_VARS: &[&str] = &[
    "THRUST_CACHE_DIR",
    "THRUST_CACHE_SALT",
    "THRUST_CALL_RESULT_DIRECT",
    "THRUST_CANDIDATE_ATOMS",
    "THRUST_CHECK_OVERFLOW",
    "THRUST_CHECK_UNCALLED_FNS",
    "THRUST_DEDUP_PRED_ARGS",
    "THRUST_EMIT_ALL_CLAUSES",
    "THRUST_ENUM_EXPANSION_DEPTH_LIMIT",
    "THRUST_FLAT_PRED_ARGS",
    "THRUST_NO_INJECT_STD",
    "THRUST_OPTIMIZED_MIR",
    "THRUST_OUTPUT_DIR",
    "THRUST_PER_INSTANCE_GENERICS",
    "THRUST_PREPROCESSOR",
    "THRUST_PREPROCESSOR_ARGS",
    "THRUST_PREPROCESSOR_TIMEOUT_SECS",
    "THRUST_PRETTY_OUTPUT",
    "THRUST_REPORT",
    "THRUST_REPORT_FILE",
    "THRUST_REPORT_FORMAT",
    "THRUST_REPORT_ONLY",
    "THRUST_REPORT_OUTCOME",
    "THRUST_SOLVER",
    "THRUST_SOLVER_ARGS",
    "THRUST_SOLVER_TIMEOUT_SECS",
    "THRUST_SPLIT",
    "THRUST_SPLIT_GOALS",
    "THRUST_THREADS",
    "THRUST_TRY_SPECS",
    "THRUST_VERIFY_ONLY",
];

/// The `THRUST_` environment variables that Thrust does not read but passes through its
/// environment: those of the test harness (`tests/ui.rs`) and of the solver wrapper
/// (`tests/thrust-pcsat-wrapper`). [`warn_unrecognized_options`] accepts them; they are not
/// recorded in the dep-info.
const PASS_THROUGH_ENV_VARS: &[&str] = &[
    "THRUST_PCSAT_CPUS",
    "THRUST_PCSAT_LABEL",
    "THRUST_PCSAT_MEMORY",
    "THRUST_PCSAT_OUTPUT",
    "THRUST_UI_CACHE_DIR",
    "THRUST_UI_CASE_STUDY",
    "THRUST_UI_SKIP_COAR",
    "THRUST_UI_SLOW",
    "THRUST_UI_THREADS",
];

/// The sorted names among `vars` that start with `THRUST_` and are in neither [`ENV_VARS`] nor
/// [`PASS_THROUGH_ENV_VARS`].
fn unrecognized_options(vars: impl Iterator<Item = String>) -> Vec<String> {
    let mut names: Vec<String> = vars
        .filter(|name| {
            name.starts_with("THRUST_")
                && !ENV_VARS.contains(&name.as_str())
                && !PASS_THROUGH_ENV_VARS.contains(&name.as_str())
        })
        .collect();
    names.sort();
    names
}

/// Warns once, on one line, of the `THRUST_` variables of the environment that are no option of
/// Thrust, and ignores them.
pub fn warn_unrecognized_options() {
    let names =
        unrecognized_options(std::env::vars_os().filter_map(|(name, _)| name.into_string().ok()));
    if !names.is_empty() {
        eprintln!("warning: unrecognized options: {}", names.join(", "));
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn unrecognized_options_names_unknown_thrust_variables_sorted() {
        let vars = [
            "THRUST_BAR",
            "PATH",
            "THRUST_SOLVER",
            "THRUST_FOO",
            "THRUSTY",
        ];
        let names = super::unrecognized_options(vars.iter().map(|v| v.to_string()));
        assert_eq!(names, ["THRUST_BAR", "THRUST_FOO"]);
    }

    /// The names in the quoted string literals of `text`.
    fn quoted_names(text: &str) -> std::collections::BTreeSet<String> {
        let mut names = std::collections::BTreeSet::new();
        for literal in text.split("\"THRUST_").skip(1) {
            let name = name_prefix(literal);
            if !name.is_empty() && literal[name.len()..].starts_with('"') {
                names.insert(format!("THRUST_{name}"));
            }
        }
        names
    }

    /// The names that occur anywhere in `text`, in a script or in a comment.
    fn bare_names(text: &str) -> std::collections::BTreeSet<String> {
        let mut names = std::collections::BTreeSet::new();
        for rest in text.split("THRUST_").skip(1) {
            let name = name_prefix(rest);
            if !name.is_empty() {
                names.insert(format!("THRUST_{name}"));
            }
        }
        names
    }

    fn name_prefix(text: &str) -> &str {
        let end = text
            .find(|c: char| !(c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_'))
            .unwrap_or(text.len());
        &text[..end]
    }

    /// [`super::ENV_VARS`] lists the `THRUST_` variables the sources name, those of `thrust-macros`,
    /// which runs in the same process, included.
    #[test]
    fn env_vars_lists_every_variable_read() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let this_file = root.join("src/lib.rs");
        let mut named = std::collections::BTreeSet::new();
        let mut dirs = vec![root.join("src"), root.join("thrust-macros/src")];
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    dirs.push(path);
                } else if path != this_file {
                    named.extend(quoted_names(&std::fs::read_to_string(&path).unwrap()));
                }
            }
        }
        let listed = super::ENV_VARS.iter().map(|v| v.to_string()).collect();
        assert_eq!(named, listed);
    }

    /// [`super::PASS_THROUGH_ENV_VARS`] lists the variables of the test harness and the solver
    /// wrapper that are no option of Thrust, and those files name no others.
    #[test]
    fn pass_through_env_vars_list_every_harness_and_wrapper_variable() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut named = std::collections::BTreeSet::new();
        for file in [
            "tests/ui.rs",
            "tests/cargo.rs",
            "tests/report.rs",
            "tests/split.rs",
        ] {
            named.extend(bare_names(
                &std::fs::read_to_string(root.join(file)).unwrap(),
            ));
        }
        let wrapper = std::fs::read_to_string(root.join("tests/thrust-pcsat-wrapper")).unwrap();
        named.extend(bare_names(&wrapper));
        let thrust_options: std::collections::BTreeSet<String> =
            super::ENV_VARS.iter().map(|v| v.to_string()).collect();
        let named: std::collections::BTreeSet<String> =
            named.difference(&thrust_options).cloned().collect();
        let listed = super::PASS_THROUGH_ENV_VARS
            .iter()
            .map(|v| v.to_string())
            .collect();
        assert_eq!(named, listed);
    }
}
