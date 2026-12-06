//! What `saga check` and `saga build` print about modules other than the one
//! being run: warnings in the project's own imported modules, and errors
//! located in the file they are in. Runs the `saga` binary on temporary
//! projects; `build` needs `erlc` on PATH.

mod common;

use std::path::{Path, PathBuf};
use std::time::Duration;

const LIMIT: Duration = Duration::from_secs(180);

/// Write `files` (relative path, contents) under a fresh directory.
fn project(fixture: &str, files: &[(&str, &str)]) -> PathBuf {
    let root = common::fresh_dir(fixture);
    for (rel, contents) in files {
        let path = root.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, contents).unwrap();
    }
    root
}

/// Run `saga <args>` in `dir`: (succeeded, stderr).
fn saga(dir: &Path, args: &[&str]) -> (bool, String) {
    let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_saga"));
    cmd.current_dir(dir).args(args);
    let output = common::run_bounded(&mut cmd, LIMIT).unwrap_or_else(|e| panic!("{e}"));
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

const BIN_TOML: &str = "[project]\nname = \"app\"\n";

#[test]
fn warnings_in_imported_modules_are_printed() {
    let root = project(
        "imported_warnings",
        &[
            (
                "app/src/Main.saga",
                "module Main\nimport Lib\nimport Deep.B\nimport Dep\n\nmain () = {\n  let in_main = 1\n  dbg (Lib.f (Deep.B.b (Dep.d 1)))\n}\n",
            ),
            (
                "app/src/Lib.saga",
                "module Lib\n\npub fun f : Int -> Int\nf n = {\n  let in_lib = 3\n  n + 1\n}\n\nhelper x = x\n",
            ),
            (
                "app/src/Deep/B.saga",
                "module Deep.B\n\npub fun b : Int -> Int\nb n = {\n  let in_b = 2\n  n\n}\n",
            ),
            (
                "app/project.toml",
                "[project]\nname = \"app\"\n\n[deps]\ndep = { path = \"../dep\" }\n",
            ),
            (
                "dep/project.toml",
                "[project]\nname = \"dep\"\n\n[library]\nmodule = \"Dep\"\nexpose = [\"Dep\"]\n",
            ),
            (
                "dep/lib/Dep.saga",
                "module Dep\n\npub fun d : Int -> Int\nd n = {\n  let in_dep = 4\n  n\n}\n",
            ),
        ],
    );
    for command in ["check", "build"] {
        let (ok, stderr) = saga(&root.join("app"), &[command]);
        assert!(ok, "`saga {command}` failed:\n{stderr}");
        let warnings: Vec<&str> = stderr
            .lines()
            .filter(|line| line.contains("Warning at"))
            .collect();
        // The entry module first, then the others by path; within a module,
        // by position. Not the dependency's.
        assert_eq!(
            warnings,
            [
                "Warning at src/Main.saga:7:7: unused variable: `in_main`",
                "Warning at src/Deep/B.saga:5:7: unused variable: `in_b`",
                "Warning at src/Lib.saga:5:7: unused variable: `in_lib`",
                "Warning at src/Lib.saga:9:1: unused function: `helper`",
            ],
            "`saga {command}`:\n{stderr}"
        );
        if command == "check" {
            assert!(stderr.contains("OK with 4 warning(s)"), "{stderr}");
        }
    }
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn lex_error_in_an_imported_module_is_shown_at_its_line() {
    let root = project(
        "imported_lex_error",
        &[
            ("project.toml", BIN_TOML),
            (
                "src/Main.saga",
                "module Main\nimport Lib\n\nmain () = dbg (Lib.f 1)\n",
            ),
            (
                "src/Lib.saga",
                "module Lib\n\npub fun f : Int -> Int\nf n = {\n  let s = \"oops\n  n\n}\n",
            ),
        ],
    );
    let (ok, stderr) = saga(&root, &["check"]);
    let _ = std::fs::remove_dir_all(&root);
    assert!(!ok);
    assert!(
        stderr.contains("Lex error at src/Lib.saga:5:11: unterminated string")
            && stderr.contains("(in module Lib, imported at src/Main.saga:2:1)"),
        "{stderr}"
    );
    assert!(
        !stderr.contains("could not scan") && !stderr.contains("unknown module"),
        "{stderr}"
    );
}

#[test]
fn library_errors_are_shown_where_they_are() {
    let toml = "[project]\nname = \"lib\"\n\n[library]\nmodule = \"Pub\"\nexpose = [\"Pub\"]\n";
    let pub_src = "module Pub\nimport Inner\n\npub fun p : Int -> Int\np n = Inner.i n\n";
    for (inner, expected) in [
        (
            "module Inner\n\npub fun i : Int -> Int\ni n = n + \"x\"\n",
            [
                "Type error at lib/Inner.saga:4:",
                "(in module Inner, imported through Pub)",
            ],
        ),
        (
            "module Inner\n\npub fun i : Int -> Int\ni n = (n + ]\n",
            [
                "Parse error at lib/Inner.saga:4:",
                "(in module Inner, imported through Pub)",
            ],
        ),
    ] {
        let root = project(
            "library_errors",
            &[
                ("project.toml", toml),
                ("lib/Pub.saga", pub_src),
                ("lib/Inner.saga", inner),
            ],
        );
        let (ok, stderr) = saga(&root, &["check"]);
        let _ = std::fs::remove_dir_all(&root);
        assert!(!ok);
        for text in expected {
            assert!(stderr.contains(text), "expected `{text}` in:\n{stderr}");
        }
    }
}

#[test]
fn errors_an_imported_module_collects_fail_its_import() {
    // Errors recorded while checking carries on (an undefined effect), and
    // `deriving` errors, must fail the module's import, not only its build.
    for (lib, expected) in [
        (
            "module Lib\n\npub fun f : Int -> Int needs {Nope}\nf n = n + 1\n",
            "Type error at src/Lib.saga:3:31: undefined effect: Nope",
        ),
        (
            "module Lib\n\npub type T = A | B deriving (Frobnicate)\n",
            "Type error at src/Lib.saga:3:5: cannot derive `Frobnicate` for type `T`",
        ),
    ] {
        let root = project(
            "imported_collected_error",
            &[
                ("project.toml", BIN_TOML),
                (
                    "src/Main.saga",
                    "module Main\nimport Lib\n\nmain () = dbg 1\n",
                ),
                ("src/Lib.saga", lib),
            ],
        );
        let (ok, stderr) = saga(&root, &["check"]);
        let _ = std::fs::remove_dir_all(&root);
        assert!(!ok, "expected `{expected}`");
        assert!(
            stderr.contains(expected),
            "expected `{expected}` in:\n{stderr}"
        );
    }
}

/// The lines of `stderr` that start an error report.
fn error_lines(stderr: &str) -> Vec<&str> {
    stderr
        .lines()
        .filter(|line| line.contains(" error at "))
        .collect()
}

#[test]
fn the_importing_module_is_checked_when_an_import_has_type_errors() {
    // `Lib` and `Other` both import `Deep.Inner`: its error is shown once.
    let root = project(
        "importer_checked_after_type_errors",
        &[
            ("project.toml", BIN_TOML),
            (
                "src/Main.saga",
                "module Main\nimport Lib\nimport Other\n\nmain () = {\n  let n : String = Lib.f 1\n  dbg (n <> Other.g True)\n}\n",
            ),
            (
                "src/Lib.saga",
                "module Lib\nimport Deep.Inner\n\npub fun f : Int -> Int\nf n = n + \"x\"\n\npub fun h : Int -> Bool\nh n = Deep.Inner.i n\n",
            ),
            (
                "src/Deep/Inner.saga",
                "module Deep.Inner\n\npub fun i : Int -> Bool\ni n = n\n",
            ),
            (
                "src/Other.saga",
                "module Other\nimport Deep.Inner\n\npub fun g : Bool -> String\ng b = if Deep.Inner.i 1 then \"y\" else 5\n",
            ),
        ],
    );
    let (ok, stderr) = saga(&root, &["check"]);
    let _ = std::fs::remove_dir_all(&root);
    assert!(!ok);
    let mut errors = error_lines(&stderr);
    errors.sort();
    assert_eq!(
        errors,
        [
            "Type error at src/Deep/Inner.saga:4:7: type mismatch: expected Bool, got Int",
            "Type error at src/Lib.saga:5:7: type mismatch: expected Int, got String",
            "Type error at src/Main.saga:6:3: type mismatch: expected String, got Int",
            "Type error at src/Other.saga:5:7: type mismatch: expected String, got Int",
        ],
        "{stderr}"
    );
}

#[test]
fn names_re_exported_by_a_module_with_errors_stay_importable() {
    // `E` fails only because `E.M` has an error; what it re-exports from
    // both `E.R` and `E.M` is still found, so `Main` gets no errors of its
    // own about them.
    let root = project(
        "re_exports_of_a_failed_module",
        &[
            ("project.toml", BIN_TOML),
            (
                "src/Main.saga",
                "module Main\nimport E (Req, mk, bad)\n\nmain () = {\n  let r : Req = mk 1\n  dbg (bad 2)\n}\n",
            ),
            (
                "src/E.saga",
                "module E\nimport E.R (pub ..)\nimport E.M (pub ..)\n",
            ),
            (
                "src/E/R.saga",
                "module E.R\n\npub type Req = Req Int\n\npub fun mk : Int -> Req\nmk n = Req n\n",
            ),
            (
                "src/E/M.saga",
                "module E.M\n\npub fun bad : Int -> Int\nbad n = n + \"x\"\n",
            ),
        ],
    );
    let (ok, stderr) = saga(&root, &["check"]);
    let _ = std::fs::remove_dir_all(&root);
    assert!(!ok);
    assert_eq!(
        error_lines(&stderr),
        ["Type error at src/E/M.saga:4:9: type mismatch: expected Int, got String"],
        "{stderr}"
    );
}

#[test]
fn an_import_that_does_not_parse_stops_only_its_importer() {
    // `Lib`'s names are unknown, so `Main` itself is not checked (its uses
    // of them would all be errors), but its other import still is.
    let root = project(
        "import_that_does_not_parse",
        &[
            ("project.toml", BIN_TOML),
            (
                "src/Main.saga",
                "module Main\nimport Lib\nimport Other\n\nmain () = dbg (Lib.f 1 + Other.g 2 + \"m\")\n",
            ),
            (
                "src/Lib.saga",
                "module Lib\n\npub fun f : Int -> Int\nf n = (n + ]\n",
            ),
            (
                "src/Other.saga",
                "module Other\n\npub fun g : Int -> Int\ng n = n + \"o\"\n",
            ),
        ],
    );
    let (ok, stderr) = saga(&root, &["check"]);
    let _ = std::fs::remove_dir_all(&root);
    assert!(!ok);
    let mut errors = error_lines(&stderr);
    errors.sort();
    assert_eq!(
        errors,
        [
            "Parse error at src/Lib.saga:4:12: expected expression, got RBracket",
            "Type error at src/Other.saga:4:7: type mismatch: expected Int, got String",
        ],
        "{stderr}"
    );
}

#[test]
fn every_module_of_an_import_cycle_reports_its_errors() {
    // `A` and `B` import each other; `A` also has a failed `deriving`.
    let root = project(
        "import_cycle_errors",
        &[
            ("project.toml", BIN_TOML),
            (
                "src/Main.saga",
                "module Main\nimport A\n\nmain () = dbg (A.a 1 + \"m\")\n",
            ),
            (
                "src/A.saga",
                "module A\nimport B\n\npub type T = X | Y deriving (Frobnicate)\n\npub fun a : Int -> Int\na n = B.b n + \"a\"\n\npub fun a2 : Int -> Int\na2 n = n\n",
            ),
            (
                "src/B.saga",
                "module B\nimport A\n\npub fun b : Int -> Int\nb n = A.a2 n + \"b\"\n",
            ),
        ],
    );
    let (ok, stderr) = saga(&root, &["check"]);
    let _ = std::fs::remove_dir_all(&root);
    assert!(!ok);
    let mut errors = error_lines(&stderr);
    errors.sort();
    assert_eq!(
        errors,
        [
            "Type error at src/A.saga:4:5: cannot derive `Frobnicate` for type `T`",
            "Type error at src/A.saga:7:7: type mismatch: expected Int, got String",
            "Type error at src/B.saga:5:7: type mismatch: expected Int, got String",
            "Type error at src/Main.saga:4:16: type mismatch: expected Int, got String",
        ],
        "{stderr}"
    );
}

#[test]
fn a_failed_deriving_in_the_entry_module_fails_the_check() {
    let root = project(
        "entry_module_deriving_error",
        &[
            ("project.toml", BIN_TOML),
            (
                "src/Main.saga",
                "module Main\n\ntype T = X | Y deriving (Frobnicate)\n\nmain () = dbg 1\n",
            ),
        ],
    );
    let (ok, stderr) = saga(&root, &["check"]);
    let _ = std::fs::remove_dir_all(&root);
    assert!(!ok, "{stderr}");
    assert_eq!(
        error_lines(&stderr),
        ["Type error at src/Main.saga:3:1: cannot derive `Frobnicate` for type `T`"],
        "{stderr}"
    );
}

#[test]
fn every_error_in_an_imported_module_is_shown() {
    let root = project(
        "imported_module_all_errors",
        &[
            ("project.toml", BIN_TOML),
            (
                "src/Main.saga",
                "module Main\nimport A\n\nmain () = dbg (A.a 1)\n",
            ),
            (
                "src/A.saga",
                "module A\nimport Deep.B\n\npub fun a : Int -> Int\na n = Deep.B.c n\n",
            ),
            (
                "src/Deep/B.saga",
                "module Deep.B\n\npub fun b : Int -> Bool\nb n = n + True\n\npub fun c : Int -> Int\nc n = n + \"x\"\n",
            ),
        ],
    );
    let (ok, stderr) = saga(&root, &["check"]);
    let _ = std::fs::remove_dir_all(&root);
    assert!(!ok);
    for text in [
        "Type error at src/Deep/B.saga:4:7: ",
        "Type error at src/Deep/B.saga:7:7: ",
    ] {
        assert!(stderr.contains(text), "expected `{text}` in:\n{stderr}");
    }
    assert_eq!(
        stderr
            .matches("(in module Deep.B, imported through A at src/Main.saga:2:1)")
            .count(),
        2,
        "{stderr}"
    );
}
