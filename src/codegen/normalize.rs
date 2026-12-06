//! Value-normal form.
//!
//! Brings a body into the form `effect_position::check_body` accepts: every
//! operand is a value (`effect_position::is_value`: a name, literal, lambda,
//! handler value or operation reference, a projection out of a value, or
//! data built only from values). Everything that computes is lifted out of
//! operand position into a `let` of its own, in evaluation order: every call
//! (pure ones too), operator, record update, bit string, `resume`, `with`,
//! and every branching form (`if`, `case`, block, `do`, `receive`). After
//! the pass such an expression is the value of a block-level
//! `let`/statement or is in tail position, and nowhere else.
//!
//! Lowering then needs two rules for a computation: in tail position it
//! gets the body's continuation; as `let x = e; rest` its continuation is
//! `fun x -> rest`.
//!
//! The variable that replaces a lifted expression keeps the expression's
//! `NodeId`, and an application chain is rebuilt on its own `App` nodes, so
//! the tables keyed by id (types, the call plan) still answer.
//!
//! Parts that are evaluated conditionally or later (`if`/`case` branches,
//! lambda bodies, handler arms, return clauses, `finally` blocks, guards)
//! are their own scope: what is lifted out of them stays inside them.
//!
//! Two forms are treated specially:
//!
//! - `a && b` / `a || b`: the right operand is evaluated only when the left
//!   one does not decide the result, so it cannot be lifted ahead of the
//!   operator. When it is a value the operator stays; otherwise the
//!   operator becomes `if a then b else False` / `if a then True else b`,
//!   whose branch is a scope of its own.
//! - A guard that is a BEAM guard expression
//!   (`effect_position::is_guard_safe`) is left exactly as written: it is
//!   emitted as a guard, where operators nest. Any other guard is a body of
//!   its own.
//!
//! The pass runs once, at each lowering root, when the call plan is frozen
//! (`normalize_body`). The nodes that perform an effect by themselves are
//! given to it only to tell an operation that takes no parameters (which
//! performs where it stands) from a reference to an operation (a value).

use super::effect_position;
use crate::ast::*;

/// Counter for generating unique temporary variable names.
struct Normalizer<'a> {
    counter: usize,
    /// The nodes that perform an effect by themselves.
    performs: &'a dyn Fn(&Expr) -> bool,
}

impl<'a> Normalizer<'a> {
    fn fresh(&mut self) -> String {
        let n = self.counter;
        self.counter += 1;
        format!("__anf{}", n)
    }

    /// Normalize a block's statements: lift nested effect calls to their own
    /// `let` bindings so they appear at statement level.
    fn normalize_stmts(&mut self, stmts: &[Annotated<Stmt>]) -> Vec<Annotated<Stmt>> {
        let mut result = Vec::new();
        for ann_stmt in stmts {
            match &ann_stmt.node {
                Stmt::Let {
                    pattern,
                    annotation,
                    value,
                    assert,
                    span,
                } => {
                    let mut lifted = Vec::new();
                    // At statement level, effect calls are fine (lower_block handles them).
                    // We only need to lift effect calls nested *inside* the value.
                    let new_value = self.normalize_top(value, &mut lifted);
                    result.extend(lifted.into_iter().map(Annotated::bare));
                    result.push(Annotated::bare(Stmt::Let {
                        pattern: pattern.clone(),
                        annotation: annotation.clone(),
                        value: new_value,
                        assert: *assert,
                        span: *span,
                    }));
                }
                Stmt::LetFun {
                    id,
                    name,
                    name_span,
                    params,
                    guard,
                    body,
                    span,
                } => {
                    let new_body = self.normalize_expr(body);
                    let new_guard = guard.as_ref().map(|g| Box::new(self.normalize_guard(g)));
                    result.push(Annotated::bare(Stmt::LetFun {
                        id: *id,
                        name: name.clone(),
                        name_span: *name_span,
                        params: params.clone(),
                        guard: new_guard,
                        body: new_body,
                        span: *span,
                    }));
                }
                Stmt::Expr(e) => {
                    let mut lifted = Vec::new();
                    let new_expr = self.normalize_top(e, &mut lifted);
                    result.extend(lifted.into_iter().map(Annotated::bare));
                    result.push(Annotated::bare(Stmt::Expr(new_expr)));
                }
            }
        }
        result
    }

    /// Normalize an expression at "statement level" -- effect calls here are
    /// left in place (lower_block handles them). Only nested effect calls
    /// inside sub-expressions are lifted.
    fn normalize_top(&mut self, expr: &Expr, lifted: &mut Vec<Stmt>) -> Expr {
        if is_effect_call(expr) {
            // Root-level effect call: leave it, but normalize its arguments.
            self.normalize_effect_args(expr, lifted)
        } else {
            // Not an effect call at root: walk sub-expressions, lifting any
            // nested effect calls.
            self.walk_expr(expr, lifted)
        }
    }

    /// Normalize an operand: its own operands first, then the expression
    /// itself, lifted into a `let` unless it is a value.
    fn normalize_and_lift(&mut self, expr: &Expr, lifted: &mut Vec<Stmt>) -> Expr {
        let normalized = self.normalize_top(expr, lifted);
        if effect_position::is_operand(&normalized, self.performs) {
            normalized
        } else {
            self.lift_operand_to_let(normalized, lifted)
        }
    }

    /// A guard: left as written when it is a BEAM guard expression,
    /// otherwise a scope of its own.
    fn normalize_guard(&mut self, guard: &Expr) -> Expr {
        if effect_position::is_guard_safe(guard) {
            guard.clone()
        } else {
            self.normalize_expr(guard)
        }
    }

    /// Normalize the arguments of an effect call (or App-chain around one),
    /// but keep the effect call itself in place.
    fn normalize_effect_args(&mut self, expr: &Expr, lifted: &mut Vec<Stmt>) -> Expr {
        let (head, apps) = peel_app_chain(expr);
        let ExprKind::EffectCall {
            name,
            qualifier,
            args: op_args,
        } = &head.kind
        else {
            return self.walk_expr(expr, lifted);
        };
        let parts: Vec<&Expr> = op_args
            .iter()
            .chain(apps.iter().map(|(_, arg)| *arg))
            .collect();
        let mut new_parts = self.normalize_parts(&parts, lifted).into_iter();
        let new_head = Expr::rebuild_like(
            head,
            ExprKind::EffectCall {
                name: name.clone(),
                qualifier: qualifier.clone(),
                args: new_parts.by_ref().take(op_args.len()).collect(),
            },
        );
        rebuild_app_chain(new_head, &apps, new_parts)
    }

    /// Normalize operands that are evaluated one after another, in the
    /// order given. Each one that is not a value is lifted, so the lifted
    /// ones keep their relative order.
    fn normalize_parts(&mut self, parts: &[&Expr], lifted: &mut Vec<Stmt>) -> Vec<Expr> {
        parts
            .iter()
            .map(|part| self.normalize_and_lift(part, lifted))
            .collect()
    }

    /// Lift an operand into its own let-binding. The variable that replaces
    /// it keeps the expression's `NodeId`, so lookups keyed on the id (the
    /// expression's type, which decides how a function value is called or
    /// passed) still answer for the value now reached through the variable.
    fn lift_operand_to_let(&mut self, expr: Expr, lifted: &mut Vec<Stmt>) -> Expr {
        let (id, span) = (expr.id, expr.span);
        let var = self.lift_to_let(expr, lifted);
        Expr {
            id,
            span,
            kind: var.kind,
        }
    }

    /// Lift an expression into a let-binding, returning a variable reference.
    fn lift_to_let(&mut self, expr: Expr, lifted: &mut Vec<Stmt>) -> Expr {
        let span = expr.span;
        let var_name = self.fresh();
        lifted.push(Stmt::Let {
            pattern: Pat::Var {
                id: NodeId::fresh(),
                name: var_name.clone(),
                span,
            },
            annotation: None,
            value: expr,
            assert: false,
            span,
        });
        Expr::synth(span, ExprKind::Var { name: var_name })
    }

    /// Walk an expression's sub-expressions, lifting any nested effect calls.
    /// The expression itself is NOT an effect call (that's handled by the caller).
    fn walk_expr(&mut self, expr: &Expr, lifted: &mut Vec<Stmt>) -> Expr {
        match &expr.kind {
            // Short-circuit operators: the right operand is evaluated only
            // when the left one does not decide the result, so it is its own
            // scope, like an `if` branch.
            ExprKind::BinOp {
                op: op @ (BinOp::And | BinOp::Or),
                left,
                right,
            } => {
                let new_left = self.normalize_and_lift(left, lifted);
                let new_right = self.normalize_expr(right);
                let kind = if !effect_position::is_operand(&new_right, self.performs) {
                    // The right operand computes, and it may only do so
                    // when the left one does not decide the result:
                    // `a && b` is `if a then b else False`, `a || b` is
                    // `if a then True else b`.
                    let decided = Box::new(Expr::synth(
                        expr.span,
                        ExprKind::Lit {
                            value: Lit::Bool(matches!(op, BinOp::Or)),
                        },
                    ));
                    let (then_branch, else_branch) = match op {
                        BinOp::And => (Box::new(new_right), decided),
                        _ => (decided, Box::new(new_right)),
                    };
                    ExprKind::If {
                        cond: Box::new(new_left),
                        then_branch,
                        else_branch,
                        multiline: false,
                    }
                } else {
                    ExprKind::BinOp {
                        op: op.clone(),
                        left: Box::new(new_left),
                        right: Box::new(new_right),
                    }
                };
                Expr::rebuild_like(expr, kind)
            }

            // Binary op: left-to-right normalization of operands.
            ExprKind::BinOp { op, left, right } => {
                let mut parts = self.normalize_parts(&[left, right], lifted).into_iter();
                let new_left = parts.next().expect("left operand");
                let new_right = parts.next().expect("right operand");
                Expr::rebuild_like(
                    expr,
                    ExprKind::BinOp {
                        op: op.clone(),
                        left: Box::new(new_left),
                        right: Box::new(new_right),
                    },
                )
            }

            // Function application (non-effect): the head, then the
            // arguments left to right. The chain is rebuilt on the same `App`
            // nodes: a partial application is never split off, since the call
            // is classified by its head and argument count.
            ExprKind::App { .. } => {
                let (head, apps) = peel_app_chain(expr);
                let parts: Vec<&Expr> = std::iter::once(head)
                    .chain(apps.iter().map(|(_, arg)| *arg))
                    .collect();
                let mut new_parts = self.normalize_parts(&parts, lifted).into_iter();
                let new_head = new_parts.next().expect("application head");
                rebuild_app_chain(new_head, &apps, new_parts)
            }

            // If: lift effect calls from condition; branches are their own scope.
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let new_cond = self.normalize_and_lift(cond, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::If {
                        cond: Box::new(new_cond),
                        then_branch: Box::new(self.normalize_expr(then_branch)),
                        else_branch: Box::new(self.normalize_expr(else_branch)),
                        multiline: false,
                    },
                )
            }

            // Case: lift from scrutinee; arms are their own scope.
            ExprKind::Case {
                scrutinee, arms, ..
            } => {
                let new_scrut = self.normalize_and_lift(scrutinee, lifted);
                let new_arms = arms
                    .iter()
                    .map(|ann| {
                        Annotated::bare(CaseArm {
                            pattern: ann.node.pattern.clone(),
                            guard: ann.node.guard.as_ref().map(|g| self.normalize_guard(g)),
                            body: self.normalize_expr(&ann.node.body),
                            span: ann.node.span,
                        })
                    })
                    .collect();
                Expr::rebuild_like(
                    expr,
                    ExprKind::Case {
                        scrutinee: Box::new(new_scrut),
                        arms: new_arms,
                        dangling_trivia: vec![],
                    },
                )
            }

            // Block: recursively normalize the block's statements.
            ExprKind::Block { stmts, .. } => {
                let new_stmts = self.normalize_stmts(stmts);
                Expr::rebuild_like(
                    expr,
                    ExprKind::Block {
                        stmts: new_stmts,
                        dangling_trivia: vec![],
                    },
                )
            }

            // Tuple: normalize each element left-to-right.
            ExprKind::Tuple { elements } => {
                let parts: Vec<&Expr> = elements.iter().collect();
                let new_elems = self.normalize_parts(&parts, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::Tuple {
                        elements: new_elems,
                    },
                )
            }

            // UnaryMinus
            ExprKind::UnaryMinus { expr: inner } => {
                let new_inner = self.normalize_and_lift(inner, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::UnaryMinus {
                        expr: Box::new(new_inner),
                    },
                )
            }

            // Lambda: normalize body in its own scope.
            ExprKind::Lambda { params, body } => Expr::rebuild_like(
                expr,
                ExprKind::Lambda {
                    params: params.clone(),
                    body: Box::new(self.normalize_expr(body)),
                },
            ),

            // With: normalize the inner expression in its own scope.
            ExprKind::With {
                expr: inner,
                handler,
            } => Expr::rebuild_like(
                expr,
                ExprKind::With {
                    expr: Box::new(self.normalize_expr(inner)),
                    handler: Box::new(self.normalize_handler(handler)),
                },
            ),

            // Resume: normalize the value.
            ExprKind::Resume { value } => {
                let new_val = self.normalize_and_lift(value, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::Resume {
                        value: Box::new(new_val),
                    },
                )
            }

            // FieldAccess: normalize the base expression.
            ExprKind::FieldAccess {
                expr: inner,
                field,
                record_name,
            } => {
                let new_inner = self.normalize_and_lift(inner, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::FieldAccess {
                        expr: Box::new(new_inner),
                        field: field.clone(),
                        record_name: record_name.clone(),
                    },
                )
            }

            // RecordCreate: normalize field values.
            ExprKind::RecordCreate {
                name,
                fields,
                record_name,
            } => {
                let new_fields = self.normalize_fields(fields, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::RecordCreate {
                        name: name.clone(),
                        fields: new_fields,
                        record_name: record_name.clone(),
                    },
                )
            }

            // AnonRecordCreate: normalize field values.
            ExprKind::AnonRecordCreate { fields } => {
                let new_fields = self.normalize_fields(fields, lifted);
                Expr::rebuild_like(expr, ExprKind::AnonRecordCreate { fields: new_fields })
            }

            ExprKind::RecordBuild { .. } => {
                unreachable!("record builds should be elaborated before normalization")
            }

            // RecordUpdate: normalize record and field values.
            ExprKind::RecordUpdate {
                record,
                fields,
                record_name,
            } => {
                let parts: Vec<&Expr> = std::iter::once(record.as_ref())
                    .chain(fields.iter().map(|(_, _, e)| e))
                    .collect();
                let mut new_parts = self.normalize_parts(&parts, lifted).into_iter();
                let new_record = new_parts.next().expect("updated record");
                let new_fields = fields
                    .iter()
                    .zip(new_parts)
                    .map(|((n, s, _), e)| (n.clone(), *s, e))
                    .collect();
                Expr::rebuild_like(
                    expr,
                    ExprKind::RecordUpdate {
                        record: Box::new(new_record),
                        fields: new_fields,
                        record_name: record_name.clone(),
                    },
                )
            }

            // Do: normalize binding expressions and success in their own scopes.
            ExprKind::Do {
                bindings,
                success,
                else_arms,
                ..
            } => {
                let new_bindings = bindings
                    .iter()
                    .map(|(p, e)| (p.clone(), self.normalize_expr(e)))
                    .collect();
                Expr::rebuild_like(
                    expr,
                    ExprKind::Do {
                        bindings: new_bindings,
                        success: Box::new(self.normalize_expr(success)),
                        dangling_trivia: vec![],
                        else_arms: else_arms
                            .iter()
                            .map(|ann| {
                                Annotated::bare(CaseArm {
                                    pattern: ann.node.pattern.clone(),
                                    guard: ann.node.guard.as_ref().map(|g| self.normalize_guard(g)),
                                    body: self.normalize_expr(&ann.node.body),
                                    span: ann.node.span,
                                })
                            })
                            .collect(),
                    },
                )
            }

            // Elaboration-only nodes
            ExprKind::DictMethodAccess {
                dict,
                trait_name,
                method_index,
            } => {
                let new_dict = self.normalize_and_lift(dict, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::DictMethodAccess {
                        dict: Box::new(new_dict),
                        trait_name: trait_name.clone(),
                        method_index: *method_index,
                    },
                )
            }

            ExprKind::DictSuperAccess {
                dict,
                trait_name,
                supertrait_index,
            } => {
                let new_dict = self.normalize_and_lift(dict, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::DictSuperAccess {
                        dict: Box::new(new_dict),
                        trait_name: trait_name.clone(),
                        supertrait_index: *supertrait_index,
                    },
                )
            }

            ExprKind::ForeignCall { module, func, args } => {
                let parts: Vec<&Expr> = args.iter().collect();
                let new_args = self.normalize_parts(&parts, lifted);
                Expr::rebuild_like(
                    expr,
                    ExprKind::ForeignCall {
                        module: module.clone(),
                        func: func.clone(),
                        args: new_args,
                    },
                )
            }

            // Bare effect op references are values. Leave them in place.
            ExprKind::EffectCall {
                name,
                qualifier,
                args,
            } => Expr::rebuild_like(
                expr,
                ExprKind::EffectCall {
                    name: name.clone(),
                    qualifier: qualifier.clone(),
                    args: args.clone(),
                },
            ),

            ExprKind::Receive {
                arms, after_clause, ..
            } => Expr::rebuild_like(
                expr,
                ExprKind::Receive {
                    arms: arms
                        .iter()
                        .map(|ann| {
                            Annotated::bare(CaseArm {
                                pattern: ann.node.pattern.clone(),
                                guard: ann.node.guard.as_ref().map(|g| self.normalize_guard(g)),
                                body: self.normalize_expr(&ann.node.body),
                                span: ann.node.span,
                            })
                        })
                        .collect(),
                    dangling_trivia: vec![],
                    after_clause: after_clause.as_ref().map(|(timeout, body)| {
                        // The timeout is an operand of the receive.
                        let timeout = self.normalize_and_lift(timeout, lifted);
                        (Box::new(timeout), Box::new(self.normalize_expr(body)))
                    }),
                },
            ),

            // Handler expressions: normalize each arm body in its own scope.
            ExprKind::HandlerExpr { body } => {
                let mut body = body.clone();
                for arm in &mut body.arms {
                    self.normalize_handler_arm(&mut arm.node);
                }
                if let Some(rc) = body.return_clause.as_mut() {
                    self.normalize_handler_arm(rc);
                }
                Expr::rebuild_like(expr, ExprKind::HandlerExpr { body })
            }

            // BitString: normalize segment values and sizes.
            ExprKind::BitString { segments } => {
                let parts: Vec<&Expr> = segments
                    .iter()
                    .flat_map(|seg| std::iter::once(&seg.value).chain(seg.size.as_deref()))
                    .collect();
                let mut new_parts = self.normalize_parts(&parts, lifted).into_iter();
                let new_segs = segments
                    .iter()
                    .map(|seg| BitSegment {
                        value: new_parts.next().expect("segment value"),
                        size: seg
                            .size
                            .as_ref()
                            .map(|_| Box::new(new_parts.next().expect("segment size"))),
                        specs: seg.specs.clone(),
                        span: seg.span,
                    })
                    .collect();
                Expr::rebuild_like(expr, ExprKind::BitString { segments: new_segs })
            }

            // Leaves: no sub-expressions to normalize.
            ExprKind::Lit { .. }
            | ExprKind::Var { .. }
            | ExprKind::Constructor { .. }
            | ExprKind::QualifiedName { .. }
            | ExprKind::DictRef { .. } => expr.clone(),
            // An ascription is its inner expression, in the same position.
            ExprKind::Ascription { expr: inner, .. } => self.normalize_top(inner, lifted),

            ExprKind::Pipe { .. }
            | ExprKind::BinOpChain { .. }
            | ExprKind::PipeBack { .. }
            | ExprKind::ComposeForward { .. }
            | ExprKind::Cons { .. }
            | ExprKind::ListLit { .. }
            | ExprKind::StringInterp { .. }
            | ExprKind::ListComprehension { .. } => {
                unreachable!("surface syntax should be desugared before normalization")
            }
        }
    }

    /// Normalize record field values, evaluated in the order written.
    fn normalize_fields(
        &mut self,
        fields: &[(String, crate::token::Span, Expr)],
        lifted: &mut Vec<Stmt>,
    ) -> Vec<(String, crate::token::Span, Expr)> {
        let parts: Vec<&Expr> = fields.iter().map(|(_, _, e)| e).collect();
        let new_parts = self.normalize_parts(&parts, lifted);
        fields
            .iter()
            .zip(new_parts)
            .map(|((n, s, _), e)| (n.clone(), *s, e))
            .collect()
    }

    /// Normalize a handler arm (or return clause) body in its own scope.
    fn normalize_handler_arm(&mut self, arm: &mut HandlerArm) {
        *arm.body = self.normalize_expr(&arm.body);
        if let Some(fb) = arm.finally_block.as_mut() {
            **fb = self.normalize_expr(fb);
        }
    }

    /// Normalize the arms and return clause written inline in a `with`, the
    /// same way the arms of a `handler` declaration are.
    fn normalize_handler(&mut self, handler: &Handler) -> Handler {
        let mut handler = handler.clone();
        if let Handler::Inline { items, .. } = &mut handler {
            for item in items {
                match &mut item.node {
                    HandlerItem::Arm(arm) | HandlerItem::Return(arm) => {
                        self.normalize_handler_arm(arm)
                    }
                    HandlerItem::Named(_) => {}
                }
            }
        }
        handler
    }

    /// Normalize an expression that starts its own scope (branches, lambda bodies, etc.).
    /// Effect calls nested here get lifted within their own block context, not the parent's.
    fn normalize_expr(&mut self, expr: &Expr) -> Expr {
        let mut lifted = Vec::new();
        let new_expr = self.normalize_top(expr, &mut lifted);
        if lifted.is_empty() {
            new_expr
        } else {
            // Wrap in a block with the lifted bindings.
            let mut stmts: Vec<Annotated<Stmt>> = lifted.into_iter().map(Annotated::bare).collect();
            stmts.push(Annotated::bare(Stmt::Expr(new_expr)));
            let kind = ExprKind::Block {
                stmts,
                dangling_trivia: vec![],
            };
            // The block stands where `expr` stood and has its value, so
            // it keeps its id: lookups keyed on the id still answer.
            Expr::rebuild_like(expr, kind)
        }
    }
}

/// Check if an expression is an applied effect call.
/// Bare effect op references like `ping!` are values, not calls.
fn is_effect_call(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::App { func, .. } => is_effect_call_head(func),
        _ => false,
    }
}

/// Check if the head of an App chain is an `EffectCall` node.
/// Used by `is_effect_call` after we've already seen at least one App wrapper,
/// so an `EffectCall` here represents an applied op rather than a bare value.
fn is_effect_call_head(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::EffectCall { .. } => true,
        ExprKind::App { func, .. } => is_effect_call_head(func),
        _ => false,
    }
}

/// Split an application chain `h a b c` into its head and, outermost last,
/// each `App` node with its argument.
fn peel_app_chain(expr: &Expr) -> (&Expr, Vec<(&Expr, &Expr)>) {
    let mut apps = Vec::new();
    let mut current = expr;
    while let ExprKind::App { func, arg } = &current.kind {
        apps.push((current, arg.as_ref()));
        current = func;
    }
    apps.reverse();
    (current, apps)
}

/// Rebuild an application chain peeled by `peel_app_chain` around a new head
/// and new arguments, keeping every `App` node's identity.
fn rebuild_app_chain(
    head: Expr,
    apps: &[(&Expr, &Expr)],
    args: impl Iterator<Item = Expr>,
) -> Expr {
    apps.iter().zip(args).fold(head, |func, ((app, _), arg)| {
        Expr::rebuild_like(
            app,
            ExprKind::App {
                func: Box::new(func),
                arg: Box::new(arg),
            },
        )
    })
}

/// Bring one body (an expression in tail position) into value-normal form,
/// the form `effect_position::check_body` accepts, given the nodes that
/// perform an effect by themselves. `counter` numbers the temporaries and is advanced,
/// so bodies normalized one after another do not reuse a name.
pub(crate) fn normalize_body(
    body: &Expr,
    performs: &dyn Fn(&Expr) -> bool,
    counter: &mut usize,
) -> Expr {
    let mut normalizer = Normalizer {
        counter: *counter,
        performs,
    };
    let normalized = normalizer.normalize_expr(body);
    *counter = normalizer.counter;
    normalized
}

#[cfg(test)]
mod tests {
    //! Regression: the call plan is keyed on `NodeId` and assumes source
    //! `App` ids survive normalization. Verify this remains true so future
    //! normalize changes don't silently break the plan's lookups.

    use super::*;
    use crate::lexer::Lexer;
    use crate::parser::Parser;

    fn parse(source: &str) -> Program {
        let tokens = Lexer::new(source).lex().expect("lex");
        Parser::new(tokens).parse_program().expect("parse")
    }

    /// Normalize every function body, with applied operations as the nodes
    /// that perform an effect.
    fn normalize_effects(program: &Program) -> Program {
        let mut counter = 0;
        let mut program = program.clone();
        for decl in &mut program {
            if let Decl::FunBinding { body, .. } = decl {
                *body = normalize_body(body, &is_effect_call, &mut counter);
            }
        }
        program
    }

    fn collect_app_ids(program: &Program) -> Vec<NodeId> {
        let mut ids = Vec::new();
        for decl in program {
            walk_decl(decl, &mut ids);
        }
        ids.sort_by_key(|id| id.0);
        ids
    }

    fn walk_decl(decl: &Decl, ids: &mut Vec<NodeId>) {
        match decl {
            Decl::FunBinding { guard, body, .. } => {
                if let Some(g) = guard {
                    walk(g, ids);
                }
                walk(body, ids);
            }
            Decl::HandlerDef {
                body,
                recovered_arms,
                ..
            } => {
                walk_handler_body(body, ids);
                for arm in recovered_arms {
                    walk_handler_arm(&arm.node, ids);
                }
            }
            Decl::ImplDef { methods, .. } => {
                for method in methods {
                    walk(&method.node.body, ids);
                }
            }
            Decl::DictConstructor {
                super_dicts,
                methods,
                ..
            } => {
                for super_dict in super_dicts {
                    walk(super_dict, ids);
                }
                for method in methods {
                    walk(method, ids);
                }
            }
            Decl::FunSignature { .. }
            | Decl::TypeDef { .. }
            | Decl::TypeAlias { .. }
            | Decl::RecordDef { .. }
            | Decl::RecordBuilderDef { .. }
            | Decl::EffectDef { .. }
            | Decl::NewEffect { .. }
            | Decl::TraitDef { .. }
            | Decl::Import { .. }
            | Decl::ModuleDecl { .. } => {}
        }
    }

    fn walk_stmt(stmt: &Stmt, ids: &mut Vec<NodeId>) {
        match stmt {
            Stmt::Let { value, .. } | Stmt::Expr(value) => walk(value, ids),
            Stmt::LetFun { guard, body, .. } => {
                if let Some(g) = guard {
                    walk(g, ids);
                }
                walk(body, ids);
            }
        }
    }

    fn walk_case_arm(arm: &CaseArm, ids: &mut Vec<NodeId>) {
        if let Some(g) = &arm.guard {
            walk(g, ids);
        }
        walk(&arm.body, ids);
    }

    fn walk_handler_body(body: &HandlerBody, ids: &mut Vec<NodeId>) {
        for arm in &body.arms {
            walk_handler_arm(&arm.node, ids);
        }
        if let Some(rc) = &body.return_clause {
            walk_handler_arm(rc, ids);
        }
    }

    fn walk_handler_arm(arm: &HandlerArm, ids: &mut Vec<NodeId>) {
        walk(&arm.body, ids);
        if let Some(fb) = &arm.finally_block {
            walk(fb, ids);
        }
    }

    fn walk_handler(handler: &Handler, ids: &mut Vec<NodeId>) {
        match handler {
            Handler::Named(_) => {}
            Handler::Inline { items, .. } => {
                for item in items {
                    match &item.node {
                        HandlerItem::Named(_) => {}
                        HandlerItem::Arm(arm) | HandlerItem::Return(arm) => {
                            walk_handler_arm(arm, ids);
                        }
                    }
                }
            }
        }
    }

    fn walk(expr: &Expr, ids: &mut Vec<NodeId>) {
        if matches!(expr.kind, ExprKind::App { .. }) {
            ids.push(expr.id);
        }
        match &expr.kind {
            ExprKind::Lit { .. }
            | ExprKind::Var { .. }
            | ExprKind::Constructor { .. }
            | ExprKind::QualifiedName { .. }
            | ExprKind::DictRef { .. } => {}
            ExprKind::App { func, arg } => {
                walk(func, ids);
                walk(arg, ids);
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                walk(cond, ids);
                walk(then_branch, ids);
                walk(else_branch, ids);
            }
            ExprKind::Case {
                scrutinee, arms, ..
            } => {
                walk(scrutinee, ids);
                for arm in arms {
                    walk_case_arm(&arm.node, ids);
                }
            }
            ExprKind::Block { stmts, .. } => {
                for stmt in stmts {
                    walk_stmt(&stmt.node, ids);
                }
            }
            ExprKind::Lambda { body, .. } => walk(body, ids),
            ExprKind::BinOp { left, right, .. } => {
                walk(left, ids);
                walk(right, ids);
            }
            ExprKind::UnaryMinus { expr } => walk(expr, ids),
            ExprKind::FieldAccess { expr, .. } => walk(expr, ids),
            ExprKind::RecordCreate { fields, .. }
            | ExprKind::AnonRecordCreate { fields }
            | ExprKind::RecordBuild { fields, .. } => {
                for (_, _, value) in fields {
                    walk(value, ids);
                }
            }
            ExprKind::RecordUpdate { record, fields, .. } => {
                walk(record, ids);
                for (_, _, value) in fields {
                    walk(value, ids);
                }
            }
            ExprKind::EffectCall { args, .. } => {
                for a in args {
                    walk(a, ids);
                }
            }
            ExprKind::With { expr, handler } => {
                walk(expr, ids);
                walk_handler(handler, ids);
            }
            ExprKind::Resume { value } => walk(value, ids),
            ExprKind::Tuple { elements } => {
                for e in elements {
                    walk(e, ids);
                }
            }
            ExprKind::ListLit { elements, .. } => {
                for e in elements {
                    walk(&e.node, ids);
                }
            }
            ExprKind::Do {
                bindings,
                success,
                else_arms,
                ..
            } => {
                for (_, e) in bindings {
                    walk(e, ids);
                }
                walk(success, ids);
                for arm in else_arms {
                    walk_case_arm(&arm.node, ids);
                }
            }
            ExprKind::Receive {
                arms, after_clause, ..
            } => {
                for arm in arms {
                    walk_case_arm(&arm.node, ids);
                }
                if let Some((timeout, body)) = after_clause {
                    walk(timeout, ids);
                    walk(body, ids);
                }
            }
            ExprKind::BitString { segments } => {
                for seg in segments {
                    walk(&seg.value, ids);
                    if let Some(size) = &seg.size {
                        walk(size, ids);
                    }
                }
            }
            ExprKind::Ascription { expr, .. } => walk(expr, ids),
            ExprKind::HandlerExpr { body } => walk_handler_body(body, ids),
            ExprKind::Pipe { segments, .. }
            | ExprKind::BinOpChain { segments, .. }
            | ExprKind::PipeBack { segments }
            | ExprKind::ComposeForward { segments } => {
                for segment in segments {
                    walk(&segment.node, ids);
                }
            }
            ExprKind::Cons { head, tail } => {
                walk(head, ids);
                walk(tail, ids);
            }
            ExprKind::StringInterp { parts, .. } => {
                for part in parts {
                    if let StringPart::Expr(e) = part {
                        walk(e, ids);
                    }
                }
            }
            ExprKind::ListComprehension { body, qualifiers } => {
                walk(body, ids);
                for q in qualifiers {
                    match q {
                        ComprehensionQualifier::Generator(_, e)
                        | ComprehensionQualifier::Let(_, e)
                        | ComprehensionQualifier::Guard(e) => walk(e, ids),
                    }
                }
            }
            ExprKind::DictMethodAccess { dict, .. } | ExprKind::DictSuperAccess { dict, .. } => {
                walk(dict, ids)
            }
            ExprKind::ForeignCall { args, .. } => {
                for arg in args {
                    walk(arg, ids);
                }
            }
        }
    }

    #[test]
    fn normalize_preserves_app_node_ids() {
        let src = r#"
fun add : Int -> Int -> Int
add x y = x + y

effect Log {
  fun log : String -> Int
}

fun main : Unit -> Int
main () = {
  let v = add 1 (add 2 3)
  let local x = add x 1
  let w = if v == 5 then local v else add v 2
  let r = case w {
    6 -> add w 1
    _ -> add w 2
  }
  add v 4
}

handler h for Log {
  log msg = {
    let x = add 1 2
    resume x
  }
  return value = add value 1
}
"#;
        let parsed = parse(src);
        let before = collect_app_ids(&parsed);
        let normalized = normalize_effects(&parsed);
        let after = collect_app_ids(&normalized);
        assert!(
            before.iter().all(|id| after.contains(id)),
            "normalize dropped some App NodeIds. Before: {:?}, After: {:?}",
            before,
            after,
        );
    }

    /// Exercise `lift_to_let`: programs containing effect calls embedded in
    /// non-effect expressions (e.g. `1 + ask!()`, `add (ask!()) 2`) force
    /// normalization to lift the effect call out into a fresh let-binding.
    /// The call-effects pre-pass keys every `App` site by NodeId, so any
    /// future normalize change that drops or rewrites those ids on the lift
    /// path would silently miscompile evidence threading. This test pins the
    /// contract: every pre-normalize App id is reachable post-normalize,
    /// even when the surrounding expression is rewritten.
    #[test]
    fn normalize_preserves_app_node_ids_through_lift_path() {
        let src = r#"
fun add : Int -> Int -> Int
add x y = x + y

effect Ask {
  fun ask : Unit -> Int
}

fun main : Unit -> Int needs {Ask}
main () = {
  let a = 1 + ask! ()
  let b = add (ask! ()) 2
  let c = add (add 1 (ask! ())) (ask! ())
  let d = if (ask! ()) == 0 then add a 1 else add b 2
  let e = case (ask! ()) {
    0 -> add c 1
    _ -> add d 2
  }
  add e (ask! ())
}
"#;
        let parsed = parse(src);
        let before = collect_app_ids(&parsed);
        let normalized = normalize_effects(&parsed);
        let after = collect_app_ids(&normalized);
        let missing: Vec<NodeId> = before
            .iter()
            .filter(|id| !after.contains(id))
            .copied()
            .collect();
        assert!(
            missing.is_empty(),
            "normalize dropped App NodeIds on the lift path: {:?}",
            missing,
        );
    }

    /// The body of `f`, normalized with applied operations as the nodes
    /// that perform.
    fn normalized_body(src: &str) -> Expr {
        let program = normalize_effects(&parse(src));
        program
            .into_iter()
            .find_map(|decl| match decl {
                Decl::FunBinding { name, body, .. } if name == "f" => Some(body),
                _ => None,
            })
            .expect("function f")
    }

    fn violations(body: &Expr) -> Vec<effect_position::Violation> {
        let mut out = Vec::new();
        effect_position::check_body(body, &is_effect_call, &mut out);
        out
    }

    /// The statements of a block, each as (bound name, value kind).
    fn block_shape(body: &Expr) -> Vec<(Option<String>, &'static str)> {
        let ExprKind::Block { stmts, .. } = &body.kind else {
            panic!("expected a block, got {:?}", body.kind);
        };
        stmts
            .iter()
            .map(|stmt| match &stmt.node {
                Stmt::Let {
                    pattern: Pat::Var { name, .. },
                    value,
                    ..
                } => (
                    Some(name.clone()),
                    effect_position::construct_name(value, &is_effect_call),
                ),
                Stmt::Let { value, .. } | Stmt::Expr(value) => (
                    None,
                    effect_position::construct_name(value, &is_effect_call),
                ),
                Stmt::LetFun { .. } => (None, "local function"),
            })
            .collect()
    }

    #[test]
    fn every_operand_that_computes_is_lifted_in_evaluation_order() {
        let body = normalized_body("f x = g (h x) (x + 1) (x, Some x)");
        assert_eq!(violations(&body), vec![]);
        assert_eq!(
            block_shape(&body),
            vec![
                (Some("__anf0".to_string()), "pure call"),
                (Some("__anf1".to_string()), "binary operator"),
                (None, "pure call"),
            ]
        );
    }

    #[test]
    fn a_body_whose_operands_are_values_is_left_alone() {
        let src = "f x = g x (fun y -> y) (x, Some x)";
        let before = parse(src);
        assert_eq!(normalize_effects(&before), before);
    }

    #[test]
    fn conditions_scrutinees_and_branches() {
        let body = normalized_body("f x = if g x then h (x + 1) else 2");
        assert_eq!(violations(&body), vec![]);
        // The condition is lifted in the enclosing scope, the operand of
        // the call in the branch stays in the branch.
        assert_eq!(
            block_shape(&body),
            vec![(Some("__anf0".to_string()), "pure call"), (None, "if")]
        );
        let ExprKind::Block { stmts, .. } = &body.kind else {
            unreachable!()
        };
        let Stmt::Expr(Expr {
            kind: ExprKind::If { then_branch, .. },
            ..
        }) = &stmts[1].node
        else {
            panic!("expected the if last");
        };
        assert_eq!(
            block_shape(then_branch),
            vec![
                (Some("__anf1".to_string()), "binary operator"),
                (None, "pure call")
            ]
        );
    }

    #[test]
    fn a_short_circuit_operator_whose_right_operand_computes_becomes_an_if() {
        let body = normalized_body("f x y = g x && h y");
        assert_eq!(violations(&body), vec![]);
        assert_eq!(
            block_shape(&body),
            vec![(Some("__anf0".to_string()), "pure call"), (None, "if")]
        );
        // With a value on the right the operator stays.
        let body = normalized_body("f x y = g x || y");
        assert_eq!(
            block_shape(&body),
            vec![
                (Some("__anf0".to_string()), "pure call"),
                (None, "`&&`/`||`")
            ]
        );
    }

    #[test]
    fn a_beam_guard_is_not_normalized_and_another_guard_is_its_own_scope() {
        let src =
            "f x = case x {\n  y when y + 1 > 2 && y < 9 -> 1\n  y when g (h y) -> 2\n  _ -> 3\n}";
        let body = normalized_body(src);
        assert_eq!(violations(&body), vec![]);
        let ExprKind::Case { arms, .. } = &body.kind else {
            panic!("expected the case to stay in tail position");
        };
        let guard = |i: usize| arms[i].node.guard.as_ref().expect("guard");
        assert!(matches!(guard(0).kind, ExprKind::BinOp { .. }));
        assert!(effect_position::is_guard_safe(guard(0)));
        assert_eq!(
            block_shape(guard(1)),
            vec![
                (Some("__anf0".to_string()), "pure call"),
                (None, "pure call")
            ]
        );
    }

    #[test]
    fn record_fields_are_lifted_in_written_order() {
        let body = normalized_body("f x = P { b: g x, a: h x }");
        assert_eq!(violations(&body), vec![]);
        let ExprKind::Block { stmts, .. } = &body.kind else {
            panic!("expected a block");
        };
        let callee = |stmt: &Stmt| match stmt {
            Stmt::Let { value, .. } => match &peel_app_chain(value).0.kind {
                ExprKind::Var { name } => name.clone(),
                other => panic!("unexpected head {other:?}"),
            },
            _ => panic!("expected a let"),
        };
        assert_eq!(callee(&stmts[0].node), "g");
        assert_eq!(callee(&stmts[1].node), "h");
    }
}
