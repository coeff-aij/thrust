use std::path::{Path, PathBuf};
use std::process::Command;

/// The query Thrust writes for `fixture`, with a solver that answers nothing. The crate name is
/// fixed, since the symbols of the query hash it.
fn emitted_query(fixture: &str) -> String {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/inline_predicate")
        .join(fixture);
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "thrust-inline-predicate-{}-{fixture_name}",
        std::process::id(),
        fixture_name = fixture.file_stem().unwrap().to_string_lossy(),
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_thrust-rustc"))
        .args(["--edition=2021", "--crate-name=fixture", "-Awarnings"])
        .args(["-C", "debug-assertions=off"])
        .arg(&fixture)
        .env("THRUST_SOLVER", "true")
        .env("THRUST_OUTPUT_DIR", &dir)
        .env_remove("THRUST_CACHE_DIR")
        .env_remove("THRUST_SPLIT")
        .env_remove("THRUST_REPORT")
        .env_remove("RUST_LOG")
        .output()
        .unwrap();
    let query = std::fs::read_to_string(dir.join("thrust_output.smt2"));
    std::fs::remove_dir_all(&dir).unwrap();
    query.unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&output.stderr)))
}

/// Naming a formula with an inline predicate leaves the query as it was with the formula
/// written out, also with a quantifier in the body at two calls.
#[test]
fn an_inline_predicate_emits_the_written_out_query() {
    assert_eq!(emitted_query("inline.rs"), emitted_query("written_out.rs"));
}
