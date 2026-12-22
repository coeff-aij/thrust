//! `thrust-spec-fix [--list] [--source-dir DIR]... <thrust-rustc> <rustc arguments...>`: applies the
//! machine-applicable suggestions of the `thrust::negated_implication` and
//! `thrust::noncanonical_bounds` lints to the sources of the crate (see the library's
//! documentation for what it edits and refuses to).
//!
//! Run it once per root of the crate; a file shared by several roots is fixed by the first.
//! `LD_LIBRARY_PATH` must name the toolchain's `lib`, as for any run of `thrust-rustc`.
//! The source directories are, by default, the directory of the root `.rs` file among the rustc
//! arguments; `--source-dir` adds others. `--list` writes nothing and prints the edits of the
//! first round as `file:start-end replacement`.

use anyhow::{bail, Context, Result};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use thrust_spec_fix::rounds::Compilation;

const USAGE: &str =
    "usage: thrust-spec-fix [--list] [--source-dir DIR]... <thrust-rustc> <rustc arguments...>";

fn real_path(path: impl AsRef<Path>) -> Result<PathBuf> {
    let path = path.as_ref();
    std::fs::canonicalize(path).with_context(|| format!("cannot resolve {}", path.display()))
}

/// The directory of the last `.rs` file among the rustc arguments.
fn directory_of_root(rustc_arguments: &[String]) -> Result<PathBuf> {
    let Some(root) = rustc_arguments.iter().rev().find(|a| a.ends_with(".rs")) else {
        bail!("no root .rs file among the arguments; give --source-dir");
    };
    let root = real_path(root)?;
    Ok(root.parent().map(Path::to_path_buf).unwrap_or(root))
}

/// Whether to only list the edits, and the compilation to fix.
fn parse_arguments(mut arguments: Vec<String>) -> Result<(bool, Compilation)> {
    let mut list_only = false;
    let mut source_dirs = Vec::new();
    while arguments
        .first()
        .is_some_and(|argument| argument.starts_with("--"))
    {
        match arguments.remove(0).as_str() {
            "--list" => list_only = true,
            "--source-dir" if !arguments.is_empty() => {
                source_dirs.push(real_path(arguments.remove(0))?)
            }
            _ => bail!(USAGE),
        }
    }
    if arguments.len() < 2 {
        bail!(USAGE);
    }
    if source_dirs.is_empty() {
        source_dirs.push(directory_of_root(&arguments[1..])?);
    }
    let command = arguments;
    Ok((
        list_only,
        Compilation {
            command,
            source_dirs,
        },
    ))
}

fn run() -> Result<()> {
    let (list_only, compilation) = parse_arguments(std::env::args().skip(1).collect())?;
    if !list_only {
        return compilation.apply();
    }
    for edit in compilation.edits()? {
        let (file, range) = (&edit.snippet.file_name, &edit.snippet.range);
        println!(
            "{file}:{}-{} {:?}",
            range.start, range.end, edit.replacement
        );
    }
    Ok(())
}

fn main() -> ExitCode {
    run().map_or_else(
        |error| {
            eprintln!("{error:#}");
            ExitCode::FAILURE
        },
        |()| ExitCode::SUCCESS,
    )
}
