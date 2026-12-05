use saga::token;
use saga::typechecker;

use super::color;

pub fn byte_offset_to_line_col(source: &str, offset: usize) -> (usize, usize) {
    let mut line = 1;
    let mut col = 1;
    for (i, ch) in source.char_indices() {
        if i >= offset {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

/// Get the source line at a 1-based line number.
fn get_source_line(source: &str, line_num: usize) -> Option<&str> {
    source.lines().nth(line_num - 1)
}

/// Print a diagnostic (error or warning) with source context and underline.
pub fn print_diagnostic(
    source: &str,
    source_path: &str,
    label: &str,
    span: Option<token::Span>,
    message: &str,
) {
    let (start_line, start_col) = if let Some(span) = span {
        byte_offset_to_line_col(source, span.start)
    } else {
        (1, 1)
    };
    let end_col = if let Some(span) = span {
        byte_offset_to_line_col(source, span.end).1
    } else {
        start_col + 1
    };

    eprintln!(
        "{} at {}:{}:{}: {}",
        label, source_path, start_line, start_col, message
    );
    if let Some(line_text) = get_source_line(source, start_line) {
        let line_num_width = start_line.to_string().len();
        eprintln!("  {} | {}", start_line, line_text);
        let underline_len = if end_col > start_col {
            end_col - start_col
        } else {
            1
        };
        eprintln!(
            "  {} | {}{}",
            " ".repeat(line_num_width),
            " ".repeat(start_col - 1),
            "^".repeat(underline_len)
        );
    }
}

pub fn print_tc_diagnostic(source: &str, source_path: &str, d: &typechecker::Diagnostic) {
    if let Some(origin) = &d.origin {
        print_imported_diagnostic(source, source_path, d, origin);
        return;
    }
    let label = match d.severity {
        typechecker::Severity::Error => &color::red("Type error"),
        typechecker::Severity::Warning => &color::yellow("Warning"),
    };
    print_diagnostic(source, source_path, label, d.span, &d.message);
}

/// An error in an imported module: shown where it is in that module, then
/// the import (in `source_path`) that loaded the module.
fn print_imported_diagnostic(
    source: &str,
    source_path: &str,
    d: &typechecker::Diagnostic,
    origin: &typechecker::DiagnosticOrigin,
) {
    let mut kind = origin.kind.clone();
    if let Some(first) = kind.get_mut(0..1) {
        first.make_ascii_uppercase();
    }
    let label = color::red(&format!("{kind} error"));
    let path = match &origin.path {
        Some(path) => display_path(path),
        None => origin.module.clone(),
    };
    print_diagnostic(&origin.source, &path, &label, origin.span, &origin.message);
    if let Some(span) = d.span {
        let (line, col) = byte_offset_to_line_col(source, span.start);
        let through = if origin.via.is_empty() {
            String::new()
        } else {
            format!(" through {}", origin.via.join(" -> "))
        };
        eprintln!(
            "  (in module {}, imported{} at {}:{}:{})",
            origin.module, through, source_path, line, col
        );
    }
}

/// An error from loading a module that nothing in the project imports from
/// source (a library's exposed module): shown where it is, then the modules
/// it was reached through.
pub fn print_module_error(d: &typechecker::Diagnostic) {
    let Some(origin) = &d.origin else {
        eprintln!("{}: {}", color::red("Error"), d.message);
        return;
    };
    let mut kind = origin.kind.clone();
    if let Some(first) = kind.get_mut(0..1) {
        first.make_ascii_uppercase();
    }
    let label = color::red(&format!("{kind} error"));
    let path = match &origin.path {
        Some(path) => display_path(path),
        None => origin.module.clone(),
    };
    print_diagnostic(&origin.source, &path, &label, origin.span, &origin.message);
    if !origin.via.is_empty() {
        eprintln!(
            "  (in module {}, imported through {})",
            origin.module,
            origin.via.join(" -> ")
        );
    }
}

/// Print the warnings found in the project's own modules other than the
/// entry module (whose warnings print when it is checked): not the stdlib's
/// or dependencies'. In path order; returns how many were printed.
pub fn print_project_module_warnings(
    result: &typechecker::CheckResult,
    project_root: &std::path::Path,
) -> usize {
    let mut modules: Vec<(String, std::path::PathBuf)> = result
        .module_check_results()
        .iter()
        .filter(|(_, module)| !module.warnings().is_empty())
        .filter_map(|(name, _)| {
            let path = result.resolve_module_path(name)?;
            let relative = path.strip_prefix(project_root).ok()?;
            let first = relative.components().next()?.as_os_str();
            (first != "deps" && first != "_build")
                .then(|| (name.clone(), relative.to_path_buf()))
        })
        .collect();
    modules.sort_by(|a, b| a.1.cmp(&b.1));
    let mut count = 0;
    for (name, relative) in modules {
        let Ok(source) = std::fs::read_to_string(project_root.join(&relative)) else {
            continue;
        };
        let path = relative.display().to_string();
        let mut warnings = result.module_check_results()[&name].warnings();
        warnings.sort_by_key(|w| w.span.map(|span| span.start));
        for w in warnings {
            print_tc_diagnostic(&source, &path, w);
            count += 1;
        }
    }
    count
}

/// `path` relative to the working directory when it is inside it.
fn display_path(path: &std::path::Path) -> String {
    std::env::current_dir()
        .ok()
        .and_then(|cwd| path.strip_prefix(cwd).ok())
        .unwrap_or(path)
        .display()
        .to_string()
}
