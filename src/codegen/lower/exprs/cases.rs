use super::*;
use crate::ast::{CaseArm, Pat};
use crate::codegen::cerl::{CArm, CExpr, CLit, CPat};
use crate::codegen::lower::util::*;
use crate::codegen::lower::*;

impl<'a> Lowerer<'a> {
    /// Lower a `case` expression over an already-bound scrutinee variable.
    ///
    /// Complex guards cannot be emitted directly in Core Erlang. When any arm
    /// contains one, we build a right-associated chain of one-arm cases so the
    /// fallthrough for each suffix is lowered exactly once.
    ///
    /// Arm bodies are in tail position: with `k`, their values go to it.
    pub(crate) fn lower_case_expr(
        &mut self,
        scrut_var: &str,
        arms: &[CaseArm],
        k: Option<&CExpr>,
    ) -> CExpr {
        let arms_ref: Vec<&CaseArm> = arms.iter().collect();
        if arms_ref
            .iter()
            .all(|arm| arm.guard.as_ref().is_none_or(is_guard_safe))
        {
            let mut lowered = self.lower_case_arms_inner(&arms_ref, k);
            let has_total_catchall = arms_ref
                .iter()
                .any(|arm| arm.guard.is_none() && Self::is_catchall_pat(&arm.pattern));
            if !has_total_catchall {
                lowered.push(CArm {
                    pat: CPat::Wildcard,
                    guard: None,
                    body: self.case_clause_error_expr(),
                });
            }
            return CExpr::Case(Box::new(CExpr::Var(scrut_var.to_string())), lowered);
        }

        self.lower_case_expr_chain(scrut_var, &arms_ref, k)
    }

    fn lower_case_arms_inner(&mut self, arms: &[&CaseArm], k: Option<&CExpr>) -> Vec<CArm> {
        let mut result = Vec::new();

        for arm in arms {
            let saved_handler_vars = self.register_dynamic_handler_pattern_vars(&arm.pattern);
            let pat = self.lower_pat(
                &arm.pattern,
                &self.constructor_atoms,
                self.handler_origin_module(),
            );

            let lowered_arm = match &arm.guard {
                None => CArm {
                    pat,
                    guard: None,
                    body: self.lower_tail(&arm.body, k.cloned()),
                },
                Some(guard) if is_guard_safe(guard) => CArm {
                    pat,
                    guard: Some(self.lower_guard(guard)),
                    body: self.lower_tail(&arm.body, k.cloned()),
                },
                Some(_guard) => {
                    unreachable!("complex guards should be handled by lower_case_expr_chain");
                }
            };
            self.restore_dynamic_handler_pattern_vars(saved_handler_vars);
            result.push(lowered_arm);
        }

        result
    }

    fn lower_case_expr_chain(
        &mut self,
        scrut_var: &str,
        arms: &[&CaseArm],
        k: Option<&CExpr>,
    ) -> CExpr {
        let mut rest = self.case_clause_error_expr();

        for arm in arms.iter().rev() {
            let rest_var = self.fresh();
            let rest_ref = CExpr::Apply(Box::new(CExpr::Var(rest_var.clone())), vec![]);
            let saved_handler_vars = self.register_dynamic_handler_pattern_vars(&arm.pattern);
            let pat = self.lower_pat(
                &arm.pattern,
                &self.constructor_atoms,
                self.handler_origin_module(),
            );
            let body_ce = self.lower_tail(&arm.body, k.cloned());

            let current = match &arm.guard {
                None => {
                    if Self::is_catchall_pat(&arm.pattern) {
                        self.bind_catchall_pattern(scrut_var, &arm.pattern, body_ce)
                    } else {
                        CExpr::Case(
                            Box::new(CExpr::Var(scrut_var.to_string())),
                            vec![
                                CArm {
                                    pat,
                                    guard: None,
                                    body: body_ce,
                                },
                                CArm {
                                    pat: CPat::Wildcard,
                                    guard: None,
                                    body: rest_ref,
                                },
                            ],
                        )
                    }
                }
                Some(guard) if is_guard_safe(guard) => CExpr::Case(
                    Box::new(CExpr::Var(scrut_var.to_string())),
                    vec![
                        CArm {
                            pat,
                            guard: Some(self.lower_guard(guard)),
                            body: body_ce,
                        },
                        CArm {
                            pat: CPat::Wildcard,
                            guard: None,
                            body: rest_ref,
                        },
                    ],
                ),
                Some(guard) => {
                    let guarded_body = CExpr::Case(
                        Box::new(self.lower_expr(guard)),
                        vec![
                            CArm {
                                pat: CPat::Lit(CLit::Atom("true".to_string())),
                                guard: None,
                                body: body_ce,
                            },
                            CArm {
                                pat: CPat::Wildcard,
                                guard: None,
                                body: rest_ref.clone(),
                            },
                        ],
                    );

                    if Self::is_catchall_pat(&arm.pattern) {
                        self.bind_catchall_pattern(scrut_var, &arm.pattern, guarded_body)
                    } else {
                        CExpr::Case(
                            Box::new(CExpr::Var(scrut_var.to_string())),
                            vec![
                                CArm {
                                    pat,
                                    guard: None,
                                    body: guarded_body,
                                },
                                CArm {
                                    pat: CPat::Wildcard,
                                    guard: None,
                                    body: rest_ref,
                                },
                            ],
                        )
                    }
                }
            };
            self.restore_dynamic_handler_pattern_vars(saved_handler_vars);

            rest = CExpr::Let(
                rest_var,
                Box::new(CExpr::Fun(vec![], Box::new(rest))),
                Box::new(current),
            );
        }

        rest
    }

    /// Lower a function clause's guard. A guard-safe one goes in the
    /// clause's `when`; any other (a call to a user function, which Erlang
    /// does not allow in a guard) is lowered as a value that the clause's
    /// body tests (see `lower_clause_case`).
    pub(crate) fn lower_clause_guard(&mut self, guard: &crate::ast::Expr) -> ClauseGuard {
        if is_guard_safe(guard) {
            ClauseGuard::Beam(self.lower_guard(guard))
        } else {
            ClauseGuard::Value(self.lower_expr(guard))
        }
    }

    /// A function's clauses as one `case` over its arguments, `scrut` (a
    /// variable, or `<A, B>` values for several). When every guard is a BEAM
    /// guard the clauses become the arms as they are. Otherwise each clause
    /// tries its pattern and guard and falls through to the clauses after it,
    /// as `lower_case_expr_chain` does for `case` arms.
    pub(crate) fn lower_clause_case(
        &mut self,
        scrut: CExpr,
        clauses: Vec<(CPat, Option<ClauseGuard>, CExpr)>,
    ) -> CExpr {
        if !clauses
            .iter()
            .any(|(_, guard, _)| matches!(guard, Some(ClauseGuard::Value(_))))
        {
            let arms = clauses
                .into_iter()
                .map(|(pat, guard, body)| CArm {
                    pat,
                    guard: guard.map(ClauseGuard::into_expr),
                    body,
                })
                .collect();
            return CExpr::Case(Box::new(scrut), arms);
        }

        let any_pat = match &scrut {
            CExpr::Values(args) => CPat::Values(vec![CPat::Wildcard; args.len()]),
            _ => CPat::Wildcard,
        };
        let mut rest = self.case_clause_error_expr();
        for (pat, guard, body) in clauses.into_iter().rev() {
            let rest_var = self.fresh();
            let rest_ref = CExpr::Apply(Box::new(CExpr::Var(rest_var.clone())), vec![]);
            let (beam_guard, body) = match guard {
                None => (None, body),
                Some(ClauseGuard::Beam(guard)) => (Some(guard), body),
                Some(ClauseGuard::Value(guard)) => (
                    None,
                    CExpr::Case(
                        Box::new(guard),
                        vec![
                            CArm {
                                pat: CPat::Lit(CLit::Atom("true".to_string())),
                                guard: None,
                                body,
                            },
                            CArm {
                                pat: CPat::Wildcard,
                                guard: None,
                                body: rest_ref.clone(),
                            },
                        ],
                    ),
                ),
            };
            let current = CExpr::Case(
                Box::new(scrut.clone()),
                vec![
                    CArm {
                        pat,
                        guard: beam_guard,
                        body,
                    },
                    CArm {
                        pat: any_pat.clone(),
                        guard: None,
                        body: rest_ref,
                    },
                ],
            );
            rest = CExpr::Let(
                rest_var,
                Box::new(CExpr::Fun(vec![], Box::new(rest))),
                Box::new(current),
            );
        }
        rest
    }

    pub(crate) fn case_clause_error_expr(&self) -> CExpr {
        CExpr::Call(
            "erlang".to_string(),
            "error".to_string(),
            vec![CExpr::Lit(CLit::Atom("case_clause".to_string()))],
        )
    }

    pub(crate) fn is_catchall_pat(pat: &Pat) -> bool {
        matches!(pat, Pat::Wildcard { .. } | Pat::Var { .. })
    }

    pub(crate) fn bind_catchall_pattern(&self, scrut_var: &str, pat: &Pat, body: CExpr) -> CExpr {
        match pat {
            Pat::Wildcard { .. } => body,
            Pat::Var { name, .. } => CExpr::Let(
                core_var(name),
                Box::new(CExpr::Var(scrut_var.to_string())),
                Box::new(body),
            ),
            _ => unreachable!("only catchall patterns should be rebound directly"),
        }
    }
}

/// A function clause's guard, lowered by `lower_clause_guard`.
pub(crate) enum ClauseGuard {
    /// A BEAM guard expression, for the clause's `when`.
    Beam(CExpr),
    /// An ordinary expression the clause's body tests.
    Value(CExpr),
}

impl ClauseGuard {
    fn into_expr(self) -> CExpr {
        match self {
            ClauseGuard::Beam(expr) | ClauseGuard::Value(expr) => expr,
        }
    }
}
