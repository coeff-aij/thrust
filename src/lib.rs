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
pub use analyze::Analyzer;
pub use chc::debug::SpanFieldsLayer;

/// The file name `std.rs` is parsed under when it is injected into the analyzed crate.
pub const INJECTED_STD_FILE_NAME: &str = "thrust std injected";

/// Whether the analyzed crate enables `specialization` itself. Thrust enables it for the
/// injected `std.rs` otherwise, and then stops at specialization in the crate's own code, which
/// rustc would reject without the feature.
pub static CRATE_ENABLES_SPECIALIZATION: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// The `THRUST_` environment variables Thrust and its test harness (`tests/ui.rs`) recognise: the
/// ones a run of Thrust reads, which decide its result, and the harness's. The driver records them
/// in the crate's dep-info, so that cargo checks a crate again when one of them changes, and
/// [`warn_unrecognized_options`] accepts no others.
pub const ENV_VARS: &[&str] = &[
    "THRUST_CACHE_DIR",
    "THRUST_CACHE_SALT",
    "THRUST_CALL_RESULT_DIRECT",
    "THRUST_CANDIDATE_ATOMS",
    "THRUST_CHECK_OVERFLOW",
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
    "THRUST_SOLVER",
    "THRUST_SOLVER_ARGS",
    "THRUST_SOLVER_TIMEOUT_SECS",
    "THRUST_SPLIT",
    "THRUST_SPLIT_GOALS",
    "THRUST_TRY_SPECS",
    "THRUST_UI_CACHE_DIR",
    "THRUST_UI_CASE_STUDY",
    "THRUST_UI_SKIP_COAR",
    "THRUST_UI_SLOW",
    "THRUST_UI_THREADS",
    "THRUST_VERIFY_ONLY",
];

/// The sorted names among `vars` that start with `THRUST_` and are not in [`ENV_VARS`].
fn unrecognized_options(vars: impl Iterator<Item = String>) -> Vec<String> {
    let mut names: Vec<String> = vars
        .filter(|name| name.starts_with("THRUST_") && !ENV_VARS.contains(&name.as_str()))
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
            "THRUST_INT_RANGE",
            "PATH",
            "THRUST_SOLVER",
            "THRUST_FOO",
            "THRUSTY",
        ];
        let names = super::unrecognized_options(vars.iter().map(|v| v.to_string()));
        assert_eq!(names, ["THRUST_FOO", "THRUST_INT_RANGE"]);
    }

    /// [`super::ENV_VARS`] lists the `THRUST_` variables the sources other than this file name,
    /// those of `thrust-macros`, which runs in the same process, and those of the test harness
    /// included.
    #[test]
    fn env_vars_lists_every_variable_read() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut files: Vec<std::path::PathBuf> =
            ["tests/ui.rs", "tests/cargo.rs", "tests/report.rs"]
                .iter()
                .map(|file| root.join(file))
                .collect();
        let mut dirs = vec![root.join("src"), root.join("thrust-macros/src")];
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    dirs.push(path);
                } else if !path.ends_with("src/lib.rs") {
                    files.push(path);
                }
            }
        }
        let mut named = std::collections::BTreeSet::new();
        for path in files {
            let text = std::fs::read_to_string(&path).unwrap();
            for literal in text.split("\"THRUST_").skip(1) {
                let name: String = literal
                    .chars()
                    .take_while(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || *c == '_')
                    .collect();
                if !name.is_empty() && literal[name.len()..].starts_with('"') {
                    named.insert(format!("THRUST_{name}"));
                }
            }
        }
        let listed: std::collections::BTreeSet<String> =
            super::ENV_VARS.iter().map(|v| v.to_string()).collect();
        assert_eq!(named, listed);
    }
}
