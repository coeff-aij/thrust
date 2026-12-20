//! `thrust-spec-fmt [--check] [--debug-check] [--list-regions] <file or directory>...`: formats the specifications of the Rust
//! files named and of those under the directories named (see the library's documentation).
//! With `--check` it changes nothing, names each file that formatting would change, and exits
//! with status 1 if there is one. A file that does not parse is named and makes the exit status
//! 1 in either mode; with `--debug-check` each formatted region is
//! checked and each region kept as written is reported on stderr, which is not an error.
//! With `--list-regions` it changes nothing and prints, for each file, the regions it would
//! format.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut check = false;
    let mut debug_check = false;
    let mut list_regions = false;
    let mut roots = vec![];
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--check" => check = true,
            "--debug-check" => debug_check = true,
            "--list-regions" => list_regions = true,
            _ if arg.starts_with('-') => {
                eprintln!(
                    "usage: thrust-spec-fmt [--check] [--debug-check] [--list-regions] <file or directory>..."
                );
                return ExitCode::from(2);
            }
            _ => roots.push(PathBuf::from(arg)),
        }
    }
    let mut files = vec![];
    for root in &roots {
        collect_rust_files(root, &mut files);
    }
    let mut clean = true;
    for file in &files {
        clean &= match list_regions {
            true => list_file_regions(file),
            false => format_file(file, check, debug_check),
        };
    }
    if clean {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn collect_rust_files(path: &Path, out: &mut Vec<PathBuf>) {
    if !path.is_dir() {
        out.push(path.to_owned());
        return;
    }
    let mut entries: Vec<PathBuf> = std::fs::read_dir(path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()))
        .map(|entry| entry.expect("a directory entry").path())
        .collect();
    entries.sort();
    for entry in entries {
        if entry.is_dir() || entry.extension().is_some_and(|ext| ext == "rs") {
            collect_rust_files(&entry, out);
        }
    }
}

/// Prints the regions of `file` that formatting would lay out; whether it parsed.
fn list_file_regions(file: &Path) -> bool {
    let src = std::fs::read_to_string(file)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
    match thrust_spec_fmt::list_regions(&src) {
        Ok(regions) => {
            regions
                .iter()
                .for_each(|region| println!("{}:{region}", file.display()));
            true
        }
        Err(e) => {
            eprintln!("{}:{e}", file.display());
            false
        }
    }
}

/// Formats `file`, or with `check` only reports whether it would change; whether it was clean.
fn format_file(file: &Path, check: bool, debug_check: bool) -> bool {
    let src = std::fs::read_to_string(file)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
    let formatted = match thrust_spec_fmt::format_source(&src, debug_check) {
        Ok(formatted) => formatted,
        Err(e) => {
            eprintln!("{}:{e}", file.display());
            return false;
        }
    };
    if debug_check {
        for kept in &formatted.kept {
            eprintln!(
                "{}:{}: left as written: {}",
                file.display(),
                kept.line,
                kept.reason
            );
        }
    }
    if formatted.text == src {
        return true;
    }
    if check {
        println!("{}: not formatted", file.display());
        return false;
    }
    std::fs::write(file, formatted.text)
        .unwrap_or_else(|e| panic!("cannot write {}: {e}", file.display()));
    true
}
