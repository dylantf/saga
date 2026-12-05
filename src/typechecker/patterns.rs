use std::collections::HashSet;

use crate::ast::{self, Annotated, Expr, Lit, Pat};
use crate::token::Span;

use super::{Checker, Diagnostic, Scheme, Type};

impl Checker {
    // --- Pattern binding ---

    /// Bind a pattern to a type, adding variables to the environment.
    pub(crate) fn bind_pattern(&mut self, pat: &Pat, ty: &Type) -> Result<(), Diagnostic> {
        match pat {
            Pat::Wildcard { .. } => Ok(()),
            Pat::Var { id, name, span, .. } => {
                self.env.insert_with_def(
                    name.clone(),
                    Scheme {
                        forall: vec![],
                        constraints: vec![],
                        ty: ty.clone(),
                    },
                    *id,
                );
                self.record_type(*id, ty);
                self.record_type_at_span(*span, ty);
                self.lsp.node_spans.insert(*id, *span);
                self.lsp.definitions.push((*id, name.clone(), *span));
                Ok(())
            }
            Pat::Lit { value, span, .. } => {
                let lit_ty = match value {
                    Lit::Int(..) => Type::int(),
                    Lit::Float(..) => Type::float(),
                    Lit::String(..) => Type::string(),
                    Lit::Bool(_) => Type::bool(),
                    Lit::Unit => Type::unit(),
                };
                self.unify_at(ty, &lit_ty, *span)
            }
            Pat::Constructor {
                id,
                name,
                args,
                span,
                ..
            } => {
                let resolved_ctor = self.resolved_constructor_name(*id, name);
                let ctor_scheme =
                    self.constructors
                        .get(&resolved_ctor)
                        .cloned()
                        .ok_or_else(|| {
                            Diagnostic::error_at(
                                *span,
                                format!("undefined constructor in pattern: {}", name),
                            )
                        })?;
                // Record reference to constructor definition for find-references/rename
                {
                    let def_id = self.lsp.constructor_def_ids.get(&resolved_ctor).copied();
                    if let Some(def_id) = def_id {
                        self.record_reference(*id, *span, def_id);
                    }
                }
                let (ctor_ty, _) = self.instantiate(&ctor_scheme);
                let mut current = ctor_ty;
                for arg_pat in args {
                    match current {
                        Type::Fun(param_ty, ret_ty, _) => {
                            self.bind_pattern(arg_pat, &param_ty)?;
                            current = *ret_ty;
                        }
                        _ => {
                            return Err(Diagnostic::error_at(
                                *span,
                                format!("constructor {} applied to too many arguments", name),
                            ));
                        }
                    }
                }
                self.unify_at(ty, &current, *span)
            }
            Pat::Record {
                name,
                fields,
                rest,
                as_name,
                id,
                span,
                ..
            } => {
                let resolved_name = self.resolved_record_type_name(*id, name);
                let info = self.records.get(&resolved_name).cloned().ok_or_else(|| {
                    Diagnostic::error_at(
                        *span,
                        format!("undefined record type in pattern: {}", name),
                    )
                })?;
                // Record the type name reference for find-references/rename
                let name_end = span.start + name.len();
                self.lsp.type_references.push((
                    crate::token::Span {
                        start: span.start,
                        end: name_end,
                    },
                    resolved_name.clone(),
                ));
                // When `..` is absent, all fields must be listed
                if !rest {
                    let pat_fields: HashSet<&str> =
                        fields.iter().map(|(f, _)| f.as_str()).collect();
                    let missing: Vec<&str> = info
                        .fields
                        .iter()
                        .filter(|(f, _)| !pat_fields.contains(f.as_str()))
                        .map(|(f, _)| f.as_str())
                        .collect();
                    if !missing.is_empty() {
                        return Err(Diagnostic::error_at(
                            *span,
                            format!(
                                "missing fields in record pattern: {}. Use `.. ` to ignore remaining fields",
                                missing.join(", ")
                            ),
                        ));
                    }
                }
                let (inst_fields, result_ty) = self.instantiate_record(&resolved_name, &info);
                self.unify_at(ty, &result_ty, *span)?;

                for (fname, alias_pat) in fields {
                    let (_, field_ty) =
                        inst_fields
                            .iter()
                            .find(|(n, _)| n == fname)
                            .ok_or_else(|| {
                                Diagnostic::error_at(
                                    *span,
                                    format!("unknown field '{}' on record {}", fname, name),
                                )
                            })?;
                    let resolved_field_ty = self.sub.apply(field_ty);
                    match alias_pat {
                        Some(pat) => self.bind_pattern(pat, &resolved_field_ty)?,
                        None => {
                            self.env.insert(
                                fname.clone(),
                                Scheme {
                                    forall: vec![],
                                    constraints: vec![],
                                    ty: resolved_field_ty.clone(),
                                },
                            );
                            self.record_type_at_span(*span, &resolved_field_ty);
                        }
                    }
                }
                if let Some(as_var) = as_name {
                    let resolved = self.sub.apply(&result_ty);
                    self.env.insert(
                        as_var.clone(),
                        Scheme {
                            forall: vec![],
                            constraints: vec![],
                            ty: resolved.clone(),
                        },
                    );
                    self.record_type_at_span(*span, &resolved);
                }
                Ok(())
            }

            Pat::Tuple { elements, span, .. } => {
                let elem_tys: Vec<Type> = elements.iter().map(|_| self.fresh_var()).collect();
                let tuple_ty = Type::Con(
                    super::canonicalize_type_name("Tuple").into(),
                    elem_tys.clone(),
                );
                self.unify_at(ty, &tuple_ty, *span)?;
                for (pat, elem_ty) in elements.iter().zip(elem_tys.iter()) {
                    self.bind_pattern(pat, elem_ty)?;
                }
                Ok(())
            }

            Pat::StringPrefix { rest, span, .. } => {
                self.unify_at(ty, &Type::string(), *span)?;
                self.bind_pattern(rest, &Type::string())
            }

            Pat::BitStringPat { segments, span, .. } => {
                self.unify_at(ty, &Type::con("BitString"), *span)?;
                // Process segments left-to-right so earlier bindings are in
                // scope for later size expressions (e.g. <<len:8, data:len/binary>>)
                for seg in segments {
                    let has_spec = |s: &ast::BitSegSpec| seg.specs.contains(s);
                    let seg_ty = if has_spec(&ast::BitSegSpec::Float) {
                        Type::float()
                    } else if has_spec(&ast::BitSegSpec::Binary) {
                        Type::con("BitString")
                    } else if matches!(
                        &seg.value,
                        Pat::Lit {
                            value: Lit::String(..),
                            ..
                        }
                    ) {
                        // String literal sugar: <<"\r\n">> matches the literal bytes.
                        Type::string()
                    } else {
                        // integer (default), utf8 — both bind as Int
                        Type::int()
                    };
                    self.bind_pattern(&seg.value, &seg_ty)?;
                    if let Some(size) = &seg.size {
                        let size_ty = self.infer_expr(size)?;
                        self.unify_at(&size_ty, &Type::int(), size.span)?;
                    }
                }
                Ok(())
            }

            Pat::AnonRecord {
                fields, rest, span, ..
            } => {
                if *rest {
                    // With `..`: unify against the expected type, then bind
                    // only the mentioned fields. This allows partial matching
                    // on anonymous records (e.g. `{ street, .. }` against
                    // `{ street: String, city: String }`).
                    self.unify_at(ty, ty, *span)?; // force resolution
                    let resolved = self.sub.apply(ty);
                    let all_fields = match &resolved {
                        Type::Record(fs) => fs.clone(),
                        _ => {
                            return Err(Diagnostic::error_at(
                                *span,
                                "anonymous record pattern with `..` requires a record type",
                            ));
                        }
                    };
                    for (fname, alias_pat) in fields {
                        let field_ty = all_fields
                            .iter()
                            .find(|(n, _)| n == fname)
                            .map(|(_, t)| t)
                            .ok_or_else(|| {
                                Diagnostic::error_at(
                                    *span,
                                    format!("unknown field '{}' in anonymous record", fname),
                                )
                            })?;
                        let resolved_field_ty = self.sub.apply(field_ty);
                        match alias_pat {
                            Some(pat) => self.bind_pattern(pat, &resolved_field_ty)?,
                            None => {
                                self.env.insert(
                                    fname.clone(),
                                    Scheme {
                                        forall: vec![],
                                        constraints: vec![],
                                        ty: resolved_field_ty.clone(),
                                    },
                                );
                                self.record_type_at_span(*span, &resolved_field_ty);
                            }
                        }
                    }
                } else {
                    // Without `..`: build exact record type from mentioned fields
                    let mut field_tys: Vec<(String, Type)> = fields
                        .iter()
                        .map(|(fname, _)| (fname.clone(), self.fresh_var()))
                        .collect();
                    field_tys.sort_by(|(a, _), (b, _)| a.cmp(b));
                    let record_ty = Type::Record(field_tys.clone());
                    self.unify_at(ty, &record_ty, *span)?;

                    for (fname, alias_pat) in fields {
                        let (_, field_ty) = field_tys.iter().find(|(n, _)| n == fname).unwrap();
                        let resolved_field_ty = self.sub.apply(field_ty);
                        match alias_pat {
                            Some(pat) => self.bind_pattern(pat, &resolved_field_ty)?,
                            None => {
                                self.env.insert(
                                    fname.clone(),
                                    Scheme {
                                        forall: vec![],
                                        constraints: vec![],
                                        ty: resolved_field_ty.clone(),
                                    },
                                );
                                self.record_type_at_span(*span, &resolved_field_ty);
                            }
                        }
                    }
                }
                Ok(())
            }
            Pat::ListPat { .. } | Pat::ConsPat { .. } | Pat::Or { .. } => {
                unreachable!("surface syntax should be desugared before typechecking")
            }
        }
    }

    // --- Exhaustiveness checking ---

    /// Build a `SimplifyCtx` for converting patterns into simplified form.
    pub(crate) fn simplify_ctx(&self) -> super::exhaustiveness::SimplifyCtx<'_> {
        super::exhaustiveness::SimplifyCtx {
            records: &self.records,
            adt_variants: &self.adt_variants,
            resolution: &self.resolution,
            sub: &self.sub,
        }
    }

    /// Check that a `let` binding pattern is irrefutable (covers all values of
    /// the type). Refutable patterns like `Ok(x)` in `let Ok(x) = expr` are
    /// rejected because the unmatched cases would crash at runtime.
    pub(crate) fn check_let_pattern_irrefutable(
        &self,
        pat: &Pat,
        ty: &Type,
    ) -> Result<(), Diagnostic> {
        use super::exhaustiveness::{self as exh, ExhaustivenessCtx, SPat};

        // Wildcards and variables are always irrefutable
        if matches!(pat, Pat::Wildcard { .. } | Pat::Var { .. }) {
            return Ok(());
        }

        let resolved = self.sub.apply(ty);

        // Only check ADT types -- primitives with constructors (like Result/Maybe)
        // are the main concern. Tuples are single-constructor and always irrefutable
        // at the top level.
        let type_name = match &resolved {
            Type::Con(name, _) => name.clone(),
            _ => return Ok(()),
        };

        if !self.adt_variants.contains_key(&type_name) {
            return Ok(());
        }

        let ctx = ExhaustivenessCtx {
            adt_variants: &self.adt_variants,
        };

        let sctx = self.simplify_ctx();
        let spat = exh::simplify_pat(pat, Some(&resolved), &sctx);
        let matrix = vec![vec![spat]];
        let wildcard_row = vec![SPat::Wildcard];

        if exh::useful(&ctx, &matrix, &wildcard_row) {
            let witnesses = exh::find_all_witnesses(&ctx, &matrix, 1);
            if !witnesses.is_empty() {
                let formatted: Vec<String> =
                    witnesses.iter().map(|w| exh::format_witness(w)).collect();
                return Err(Diagnostic::error_at(
                    pat.span(),
                    format!(
                        "refutable pattern in let binding: not covered: {}",
                        formatted.join(", ")
                    ),
                ));
            }
            return Err(Diagnostic::error_at(
                pat.span(),
                "refutable pattern in let binding",
            ));
        }

        Ok(())
    }

    /// Check whether case arms exhaustively cover a type using Maranget's
    /// usefulness algorithm. Also detects unreachable/redundant arms.
    pub(crate) fn check_exhaustiveness(
        &self,
        arms: &[Annotated<ast::CaseArm>],
        scrutinee_ty: &Type,
        span: Span,
    ) -> Result<(), Diagnostic> {
        use super::exhaustiveness::{self as exh, ExhaustivenessCtx, SPat};

        let resolved = self.sub.apply(scrutinee_ty);

        // Anonymous record types: go straight to Maranget (single-constructor,
        // but field sub-patterns may be refutable).
        let is_anon_record = matches!(&resolved, Type::Record(_));

        if !is_anon_record {
            // Skip exhaustiveness for unresolved type variables and arrow types
            match &resolved {
                Type::Con(_, _) => {}
                _ => return Ok(()),
            };
        }

        let type_name = match &resolved {
            Type::Con(name, _) => name.clone(),
            Type::Record(_) => String::new(), // anonymous records have no type name
            _ => unreachable!(),
        };

        // For primitive types with infinite value sets (Int, Float, String),
        // exhaustiveness requires an unguarded wildcard/variable catchall arm.
        if !is_anon_record
            && !self.adt_variants.contains_key(&type_name)
            && [
                super::canonicalize_type_name("Int"),
                super::canonicalize_type_name("Float"),
                super::canonicalize_type_name("String"),
            ]
            .contains(&type_name.as_str())
        {
            let has_catchall = arms.iter().any(|arm| {
                arm.node.guard.is_none()
                    && matches!(&arm.node.pattern, Pat::Wildcard { .. } | Pat::Var { .. })
            });
            if !has_catchall {
                return Err(Diagnostic::error_at(
                    span,
                    format!(
                        "non-exhaustive pattern match on {}: add a wildcard `_` or variable pattern",
                        type_name
                    ),
                ));
            }
            return Ok(());
        }

        // For non-ADT, non-primitive types (e.g. Unit), skip.
        // Tuples and anonymous records are allowed through -- they're
        // single-constructor types handled by the Maranget algorithm.
        if !is_anon_record
            && !self.adt_variants.contains_key(&type_name)
            && type_name != super::canonicalize_type_name("Tuple")
        {
            return Ok(());
        }

        let ctx = ExhaustivenessCtx {
            adt_variants: &self.adt_variants,
        };
        let sctx = self.simplify_ctx();

        // Build pattern matrix from arms (skip guarded arms for coverage,
        // but include them for redundancy checking)
        let mut matrix: Vec<Vec<SPat>> = Vec::new();

        for arm in arms {
            let arm = &arm.node;
            let spat = exh::simplify_pat(&arm.pattern, Some(&resolved), &sctx);
            let row = vec![spat.clone()];

            // Redundancy check: is this arm useful w.r.t. prior unguarded arms?
            if arm.guard.is_none() && !exh::useful(&ctx, &matrix, &row) {
                let pat_str = exh::format_witness(&[spat]);
                return Err(Diagnostic::error_at(
                    arm.pattern.span(),
                    format!("unreachable pattern: {} already covered", pat_str),
                ));
            }

            // Only unguarded arms contribute to coverage
            if arm.guard.is_none() {
                matrix.push(row);
            }
        }

        // Exhaustiveness check: is a wildcard useful against the full matrix?
        let wildcard_row = vec![SPat::Wildcard];
        if exh::useful(&ctx, &matrix, &wildcard_row) {
            // Collect all uncovered witnesses for a complete error message
            let witnesses = exh::find_all_witnesses(&ctx, &matrix, 1);
            if !witnesses.is_empty() {
                let formatted: Vec<String> =
                    witnesses.iter().map(|w| exh::format_witness(w)).collect();
                return Err(Diagnostic::error_at(
                    span,
                    format!(
                        "non-exhaustive pattern match: missing {}",
                        formatted.join(", ")
                    ),
                ));
            }
            return Err(Diagnostic::error_at(span, "non-exhaustive pattern match"));
        }

        Ok(())
    }

    /// Check do...else exhaustiveness: for each binding `pat <- expr`, find the
    /// constructors of the expr type NOT matched by `pat` (the "bail" constructors),
    /// and verify the else arms cover them all.
    pub(crate) fn check_do_exhaustiveness(
        &self,
        bindings: &[(Pat, Expr)],
        binding_types: &[Type],
        else_arms: &[Annotated<ast::CaseArm>],
        span: Span,
    ) -> Result<(), Diagnostic> {
        use super::exhaustiveness::{self as exh, ExhaustivenessCtx, SPat};

        // Collect all bail constructors needed across all bindings
        let mut needed: HashSet<String> = HashSet::new();

        for ((pat, _), ty) in bindings.iter().zip(binding_types.iter()) {
            let resolved = self.sub.apply(ty);
            let type_name = match &resolved {
                Type::Con(name, _) => name,
                _ => continue,
            };
            let all_variants = match self.adt_variants.get(type_name) {
                Some(v) => v,
                None => continue,
            };

            // If the binding pattern is a wildcard/var, it matches everything -- no bail
            match pat {
                Pat::Wildcard { .. } | Pat::Var { .. } => continue,
                _ => {}
            }

            // Find which constructor the binding pattern matches. The resolver
            // records canonical constructor identities, and adt_variants uses
            // the same canonical identities.
            let matched = match pat {
                Pat::Constructor { id, name, .. } => {
                    Some(self.resolution.constructor(*id).unwrap_or(name.as_str()))
                }
                Pat::Lit {
                    value: Lit::Bool(b),
                    ..
                } => all_variants
                    .iter()
                    .find(|(v, _)| v.ends_with(if *b { "True" } else { "False" }))
                    .map(|(v, _)| v.as_str()),
                _ => None,
            };

            for (v, _arity) in all_variants {
                if matched != Some(v.as_str()) {
                    needed.insert(v.clone());
                }
            }
        }

        if needed.is_empty() {
            return Ok(());
        }

        // Use Maranget to check else arm coverage
        let ctx = ExhaustivenessCtx {
            adt_variants: &self.adt_variants,
        };
        let sctx = self.simplify_ctx();

        // Build a matrix from else arms (each is a single-column pattern)
        let matrix: Vec<Vec<SPat>> = else_arms
            .iter()
            .filter(|arm| arm.node.guard.is_none())
            .map(|arm| vec![exh::simplify_pat(&arm.node.pattern, None, &sctx)])
            .collect();

        // Check that each needed bail constructor is covered
        let mut missing_ctors = Vec::new();
        for ctor_name in &needed {
            let arity = self
                .adt_variants
                .values()
                .flat_map(|v| v.iter())
                .find(|(n, _)| n == ctor_name)
                .map(|(_, a)| *a)
                .unwrap_or(0);
            let row = vec![SPat::Constructor(
                ctor_name.clone(),
                vec![SPat::Wildcard; arity],
            )];
            if exh::useful(&ctx, &matrix, &row) {
                missing_ctors.push(exh::format_witness(&row));
            }
        }

        if missing_ctors.is_empty() {
            Ok(())
        } else {
            missing_ctors.sort();
            Err(Diagnostic::error_at(
                span,
                format!(
                    "non-exhaustive do...else: missing {}",
                    missing_ctors.join(", ")
                ),
            ))
        }
    }
}
