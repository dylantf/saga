//! Regression cases in `tests/regressions/`: programs that once failed to
//! compile, crashed, or printed the wrong thing (most were first written as
//! bug repros). Each runs through the `saga` binary, from a copy in a
//! temporary directory, so multi-module projects go through the same module
//! loading and build as `saga run` does:
//!
//! - a directory with `project.toml` and `expected_output`: `saga run`, whose
//!   standard output must equal `expected_output`;
//! - a directory with `project.toml` and a `tests/` suite but no
//!   `expected_output`: `saga test`, which must pass;
//! - `standalone/<name>.saga` with `<name>.expected`: `saga run <name>.saga`.
//!
//! To add a case, add one of these with the output the program should print.
//! Requires `erlc` and `erl` on PATH.

mod common;

use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// Wall-clock limit for one `saga` run (it compiles the stdlib first).
const LIMIT: Duration = Duration::from_secs(180);

enum Case {
    /// `saga run` in `dir` (on `file` for a standalone program); stdout must
    /// equal `expected`.
    Run {
        dir: PathBuf,
        file: Option<String>,
        expected: String,
    },
    /// `saga test` in `dir`; it must pass.
    Tests { dir: PathBuf },
}

fn regressions_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/regressions")
}

fn cases() -> Vec<(String, Case)> {
    let root = regressions_dir();
    let mut cases = Vec::new();
    let mut entries: Vec<PathBuf> = std::fs::read_dir(&root)
        .expect("read tests/regressions")
        .map(|entry| entry.unwrap().path())
        .collect();
    entries.sort();
    for dir in entries {
        let name = dir.file_name().unwrap().to_string_lossy().into_owned();
        if name == "standalone" {
            let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .filter(|path| path.extension().is_some_and(|ext| ext == "saga"))
                .collect();
            files.sort();
            for file in files {
                let stem = file.file_stem().unwrap().to_string_lossy().into_owned();
                let expected = std::fs::read_to_string(file.with_extension("expected"))
                    .unwrap_or_else(|_| panic!("standalone/{stem}.saga has no {stem}.expected"));
                cases.push((
                    format!("standalone/{stem}"),
                    Case::Run {
                        dir: dir.clone(),
                        file: Some(format!("{stem}.saga")),
                        expected,
                    },
                ));
            }
        } else if dir.join("project.toml").exists() {
            let case = match std::fs::read_to_string(dir.join("expected_output")) {
                Ok(expected) => Case::Run {
                    dir: dir.clone(),
                    file: None,
                    expected,
                },
                Err(_) if dir.join("tests").is_dir() => Case::Tests { dir: dir.clone() },
                Err(_) => panic!("{name} has neither `expected_output` nor a `tests/` suite"),
            };
            cases.push((name, case));
        } else if dir.is_dir() {
            panic!("{name} is not a project (no project.toml) or `standalone`");
        }
    }
    cases
}

/// Copy `from` into `to`, leaving out build output.
fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        let target = to.join(entry.file_name());
        if path.is_dir() {
            if entry.file_name() != "_build" {
                copy_dir(&path, &target);
            }
        } else {
            std::fs::copy(&path, &target).unwrap();
        }
    }
}

fn run_case(name: &str, case: &Case) -> Result<(), String> {
    let (dir, args): (&Path, Vec<&str>) = match case {
        Case::Run { dir, file, .. } => {
            let mut args = vec!["run"];
            args.extend(file.as_deref());
            (dir, args)
        }
        Case::Tests { dir } => (dir, vec!["test"]),
    };
    let work = common::fresh_dir(&format!("regression_{}", name.replace('/', "_")));
    copy_dir(dir, &work);
    let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_saga"));
    cmd.current_dir(&work)
        .args(&args)
        .stdin(std::process::Stdio::null());
    let output = common::run_bounded(&mut cmd, LIMIT);
    let _ = std::fs::remove_dir_all(&work);
    let output = output?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        return Err(format!(
            "`saga {}` failed ({})\nstdout:\n{stdout}\nstderr:\n{stderr}",
            args.join(" "),
            output.status
        ));
    }
    match case {
        Case::Run { expected, .. } if stdout != *expected => Err(format!(
            "unexpected output\n--- expected:\n{expected}--- got:\n{stdout}--- stderr:\n{stderr}"
        )),
        _ => Ok(()),
    }
}

#[test]
fn regression_cases_produce_their_expected_output() {
    let cases = cases();
    assert!(!cases.is_empty(), "no regression cases found");
    let workers = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(cases.len());
    let next = AtomicUsize::new(0);
    let failures = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some((name, case)) = cases.get(index) else {
                        break;
                    };
                    if let Err(e) = run_case(name, case) {
                        failures.lock().unwrap().push(format!("{name}: {e}"));
                    }
                }
            });
        }
    });
    let mut failures = failures.into_inner().unwrap();
    failures.sort();
    assert!(
        failures.is_empty(),
        "{} of {} regression case(s) failed:\n\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n\n")
    );
}
