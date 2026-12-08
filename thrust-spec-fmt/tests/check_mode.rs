//! `--check` changes nothing and reports by its exit status; without it the file is rewritten.

use std::process::Command;

const UNFORMATTED: &str = "#[thrust_macros::requires(x  >=  0)]\nfn f(x: i64) {}\n";
const FORMATTED: &str = "#[thrust_macros::requires(x >= 0)]\nfn f(x: i64) {}\n";

fn run(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_thrust-spec-fmt"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn check_reports_and_formatting_rewrites() {
    let dir = std::env::temp_dir().join(format!("thrust-spec-fmt-check-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("a.rs");
    std::fs::write(&file, UNFORMATTED).unwrap();
    let path = file.to_str().unwrap();

    let check = run(&["--check", path]);
    assert_eq!(check.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&check.stdout).contains("not formatted"));
    assert_eq!(std::fs::read_to_string(&file).unwrap(), UNFORMATTED);

    assert!(run(&[dir.to_str().unwrap()]).status.success());
    assert_eq!(std::fs::read_to_string(&file).unwrap(), FORMATTED);
    assert_eq!(run(&["--check", path]).status.code(), Some(0));

    std::fs::write(&file, "fn f( {").unwrap();
    assert_eq!(run(&["--check", path]).status.code(), Some(1));
    std::fs::remove_dir_all(&dir).unwrap();
}
