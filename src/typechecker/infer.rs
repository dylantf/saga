use std::collections::HashSet;

use crate::ast::{Annotated, BinOp, CaseArm, Decl, Expr, ExprKind, Lit, NodeId, Pat, Stmt};

use super::{Checker, Diagnostic, EffectRow, Scheme, Type};
use crate::token::Span;

/// The `self.handlers` entries a block's `let` bindings replaced, with what
/// each name held before (`None` if it was unbound), in binding order.
pub(crate) type ShadowedHandlers = Vec<(String, Option<super::HandlerInfo>)>;

/// The row variables (open tails of effect rows) anywhere in `ty`.
pub(crate) fn collect_row_tail_vars(ty: &Type, out: &mut Vec<u32>) {
    match ty {
        Type::Fun(param, ret, row) => {
            for id in row.tail_var_ids() {
                if !out.contains(&id) {
                    out.push(id);
                }
            }
            for entry in &row.effects {
                for arg in &entry.args {
                    collect_row_tail_vars(arg, out);
                }
            }
            collect_row_tail_vars(param, out);
            collect_row_tail_vars(ret, out);
        }
        Type::Con(_, args) => args.iter().for_each(|arg| collect_row_tail_vars(arg, out)),
        Type::Record(fields) => fields
            .iter()
            .for_each(|(_, ty)| collect_row_tail_vars(ty, out)),
        Type::Var(_) | Type::Error => {}
    }
}

/// A lambda argument of a call, inferred once the whole spine has
/// constrained the callee's row variables.
#[derive(Clone)]
struct DeferredLambda<'a> {
    arg_expr: &'a Expr,
    params: &'a [Pat],
    body: &'a Expr,
    param_ty: Type,
}

fn collect_app_spine<'a>(
    expr: &'a Expr,
    args: &mut Vec<&'a Expr>,
    apps: &mut Vec<&'a Expr>,
) -> &'a Expr {
    match &expr.kind {
        ExprKind::App { func, arg } => {
            let head = collect_app_spine(func, args, apps);
            args.push(arg);
            apps.push(expr);
            head
        }
        _ => expr,
    }
}

/// If `expr` is a desugared list literal (a right-nested `Cons` spine
/// terminated by `Nil`), returns the element expressions in source order.
/// Otherwise returns `None`. Surface `[a, b, c]` desugars to
/// `Cons a (Cons b (Cons c Nil))` before typechecking; the empty list `[]`
/// desugars directly to a bare `Nil` constructor (no `App` wrapper) so it
/// never reaches the application chain. A hand-written `Cons x rest` where
/// `rest` is not itself a literal spine returns `None` and is processed by
/// the regular pairwise inference path.
pub(super) fn collect_list_literal_elements(expr: &Expr) -> Option<Vec<&Expr>> {
    let mut elements = Vec::new();
    let mut current = expr;
    loop {
        let ExprKind::App {
            func: outer,
            arg: tail,
        } = &current.kind
        else {
            return None;
        };
        let ExprKind::App {
            func: inner,
            arg: elem,
        } = &outer.kind
        else {
            return None;
        };
        let ExprKind::Constructor { name, .. } = &inner.kind else {
            return None;
        };
        if name != "Cons" {
            return None;
        }
        elements.push(elem.as_ref());
        match &tail.kind {
            ExprKind::Constructor {
                name: tail_name, ..
            } if tail_name == "Nil" => {
                return Some(elements);
            }
            ExprKind::App { .. } => {
                current = tail.as_ref();
            }
            _ => return None,
        }
    }
}

/// The type of a lambda `fun p1 .. pn -> body`: a curried arrow whose effect
/// row sits on the arrow of the *last* parameter, the same placement a
/// declared `fun f : P1 -> .. -> Pn -> R needs {E}` gets. The body runs only
/// once every parameter has been supplied, so that is the arrow whose
/// application performs the effects. Arrows inside `body_ty` (a lambda that
/// returns a function) are not touched: they carry their own rows.
fn curried_lambda_type(param_types: Vec<Type>, body_ty: Type, body_effs: EffectRow) -> Type {
    let mut params = param_types.into_iter().rev();
    let Some(last_param) = params.next() else {
        return body_ty;
    };
    let mut ty = if body_effs.is_empty() {
        Type::arrow(last_param, body_ty)
    } else {
        Type::Fun(Box::new(last_param), Box::new(body_ty), body_effs)
    };
    for param_ty in params {
        ty = Type::arrow(param_ty, ty);
    }
    ty
}

/// `ty` with the row of its `n`th arrow (1-based, outermost first) replaced.
fn with_row_on_arrow(ty: Type, n: usize, row: EffectRow) -> Type {
    match ty {
        Type::Fun(param, ret, _) if n == 1 => Type::Fun(param, ret, row),
        Type::Fun(param, ret, own) if n > 1 => {
            Type::Fun(param, Box::new(with_row_on_arrow(*ret, n - 1, row)), own)
        }
        other => other,
    }
}

impl Checker {
    /// When a bare `Var` lookup fails, probe `scope_map.trait_methods` with
    /// the same tier-based shadowing rule the resolver uses. Locally defined
    /// traits (canonical name prefixed by `current_module`) take precedence;
    /// imports are consulted only when no local trait contributes the name.
    /// Within the chosen tier, exactly one candidate is unambiguous and the
    /// resolver would have routed it via the canonical env entry — if we got
    /// here it means the chosen tier has >1 candidates, so emit an
    /// ambiguous-method diagnostic listing them. Returns None when neither
    /// tier contributes (the caller falls back to "undefined variable").
    fn bare_trait_method_ambiguity_diag(
        &self,
        method_name: &str,
        span: Span,
    ) -> Option<Diagnostic> {
        let candidates = self.scope_map.trait_methods.get(method_name)?;
        let local_prefix = self.current_module.as_deref().map(|m| format!("{}.", m));
        let (locals, imports): (Vec<&String>, Vec<&String>) = candidates
            .iter()
            .partition(|c| local_prefix.as_deref().is_some_and(|p| c.starts_with(p)));
        let chosen = if !locals.is_empty() { locals } else { imports };
        if chosen.len() < 2 {
            return None;
        }
        let mut names: Vec<String> = chosen.into_iter().cloned().collect();
        names.sort();
        let display = names.join(", ");
        Some(Diagnostic::error_at(
            span,
            format!(
                "ambiguous trait method '{}': found in [{}]; qualify the call (e.g. `{}.{}`)",
                method_name, display, names[0], method_name
            ),
        ))
    }

    // --- Expression inference ---
    //
    // Effects accumulate on self.effect_row automatically. Isolation scopes
    // (handlers, lambdas, local funs) use save_effects/restore_effects.

    /// Infer an expression's type. Every expression goes through here (or
    /// through `infer_expr_against` / `infer_arg_against`, which record the
    /// same way), so on success the node's type is written to the codegen
    /// type table. The write is last-wins: a node that is inferred again
    /// replaces its earlier entry.
    pub(crate) fn infer_expr(&mut self, expr: &Expr) -> Result<Type, Diagnostic> {
        let ty = self.infer_expr_inner(expr)?;
        self.record_expr_type(expr.id, &ty);
        Ok(ty)
    }

    fn infer_expr_inner(&mut self, expr: &Expr) -> Result<Type, Diagnostic> {
        let span = expr.span;
        let node_id = expr.id;
        match &expr.kind {
            ExprKind::Lit { value, .. } => Ok(match value {
                Lit::Int(..) => Type::int(),
                Lit::Float(..) => Type::float(),
                Lit::String(..) => Type::string(),
                Lit::Bool(_) => Type::bool(),
                Lit::Unit => Type::unit(),
            }),

            ExprKind::Var { name, .. } => {
                let resolved_name = self.resolved_value_name(node_id, name);
                let env_lookup = self.env.get(&resolved_name);
                if let Some(scheme) = env_lookup {
                    let scheme = scheme.clone();
                    self.note_local_fun_self_ref(&resolved_name, node_id);
                    // Propagate effect type params from callee's annotations.
                    let effect_key = if self
                        .effect_meta
                        .fun_type_constraints
                        .contains_key(&resolved_name)
                    {
                        resolved_name.clone()
                    } else {
                        name.clone()
                    };
                    if let Some(constraints) = self
                        .effect_meta
                        .fun_type_constraints
                        .get(&effect_key)
                        .cloned()
                    {
                        for (effect_name, concrete_types) in &constraints {
                            if let Some(info) = self.effects.get(effect_name).cloned() {
                                let mapping: std::collections::HashMap<u32, Type> = info
                                    .type_params
                                    .iter()
                                    .zip(concrete_types.iter())
                                    .map(|(&param_id, ty)| (param_id, ty.clone()))
                                    .collect();
                                self.effect_meta
                                    .type_param_cache
                                    .insert(effect_name.clone(), mapping);
                            }
                        }
                    }
                    let (ty, constraints) = self.instantiate(&scheme);
                    let ty = self.note_open_row_reference(name, ty, &constraints, span, node_id);
                    self.note_call_constraint_order(node_id, &constraints);
                    for (trait_name, trait_ty, extra_types) in constraints {
                        self.trait_state.pending_constraints.push((
                            trait_name,
                            extra_types,
                            trait_ty,
                            span,
                            node_id,
                        ));
                    }
                    self.record_type(node_id, &ty);
                    let def_id = self.env.def_id(&resolved_name);
                    if let Some(def_id) = def_id {
                        self.record_reference(node_id, span, def_id);
                    }
                    if let Some(info) = self.handlers.get(&resolved_name)
                        && matches!(&ty, Type::Con(con, _) if con == super::canonicalize_type_name("Handler"))
                    {
                        self.check_handler_value(
                            node_id,
                            info,
                            &format!("handler `{name}`"),
                            span,
                        )?;
                    }
                    Ok(ty)
                } else if let Some(diag) = self.bare_trait_method_ambiguity_diag(name, span) {
                    Err(diag)
                } else {
                    Err(Diagnostic::error_at(
                        span,
                        format!("undefined variable: {}", name),
                    ))
                }
            }

            ExprKind::Constructor { name, .. } => {
                let resolved_ctor = self.resolved_constructor_name(node_id, name);
                let ctor_lookup = self.constructors.get(&resolved_ctor);
                if let Some(scheme) = ctor_lookup {
                    let scheme = scheme.clone();
                    let (ty, _) = self.instantiate(&scheme);
                    self.record_type(node_id, &ty);
                    let def_id = self.lsp.constructor_def_ids.get(&resolved_ctor).copied();
                    if let Some(def_id) = def_id {
                        self.record_reference(node_id, span, def_id);
                    }
                    Ok(ty)
                } else {
                    Err(Diagnostic::error_at(
                        span,
                        format!("undefined constructor: {}", name),
                    ))
                }
            }

            ExprKind::App { .. } => self.infer_app_chain_with_expected(expr, None),

            ExprKind::BinOp {
                op, left, right, ..
            } => {
                let left_ty = self.infer_expr(left)?;
                let right_ty = self.infer_expr(right)?;
                match op {
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::FloatDiv
                    | BinOp::IntDiv
                    | BinOp::Mod
                    | BinOp::FloatMod => {
                        self.unify_at(&left_ty, &right_ty, span)?;
                        self.trait_state.pending_constraints.push((
                            "Num".into(),
                            vec![],
                            left_ty.clone(),
                            span,
                            node_id,
                        ));
                        Ok(left_ty)
                    }
                    BinOp::Eq | BinOp::NotEq => {
                        self.unify_at(&left_ty, &right_ty, span)?;
                        self.trait_state.pending_constraints.push((
                            "Eq".into(),
                            vec![],
                            left_ty.clone(),
                            span,
                            node_id,
                        ));
                        Ok(Type::bool())
                    }
                    BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq => {
                        self.unify_at(&left_ty, &right_ty, span)?;
                        let ord_name = self
                            .resolve_trait_name("Ord")
                            .unwrap_or_else(|| "Ord".into());
                        self.trait_state.pending_constraints.push((
                            ord_name,
                            vec![],
                            left_ty.clone(),
                            span,
                            node_id,
                        ));
                        Ok(Type::bool())
                    }
                    BinOp::And | BinOp::Or => {
                        self.unify_at(&left_ty, &Type::bool(), span)?;
                        self.unify_at(&right_ty, &Type::bool(), span)?;
                        Ok(Type::bool())
                    }
                    BinOp::Concat => {
                        self.unify_at(&left_ty, &right_ty, span)?;
                        let semigroup_name = self
                            .resolve_trait_name("Semigroup")
                            .unwrap_or_else(|| "Semigroup".into());
                        self.trait_state.pending_constraints.push((
                            semigroup_name,
                            vec![],
                            left_ty.clone(),
                            span,
                            node_id,
                        ));
                        Ok(left_ty)
                    }
                }
            }

            ExprKind::UnaryMinus { expr: inner, .. } => {
                let ty = self.infer_expr(inner)?;
                self.trait_state.pending_constraints.push((
                    "Num".into(),
                    vec![],
                    ty.clone(),
                    span,
                    node_id,
                ));
                Ok(ty)
            }

            ExprKind::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let cond_ty = self.infer_expr(cond)?;
                self.unify_at(&cond_ty, &Type::bool(), cond.span)?;
                let then_ty = self.infer_expr(then_branch)?;
                let else_ty = self.infer_expr(else_branch)?;
                // Join rather than pairwise unify so the two branches'
                // effect rows (when both are function-valued) union into
                // a single row variable instead of pinning to one side.
                // For non-function types `join_branch_types` falls back to
                // plain unification.
                self.join_branch_types(&[then_ty, else_ty], span)
            }

            ExprKind::Block { stmts, .. } => self.infer_block(stmts),

            ExprKind::Lambda { params, body, .. } => {
                let ty = self.infer_lambda(params, body)?;
                self.record_type(node_id, &ty);
                Ok(ty)
            }

            ExprKind::Case {
                scrutinee, arms, ..
            } => {
                let scrut_ty = self.infer_expr(scrutinee)?;
                let mut arm_tys: Vec<Type> = Vec::with_capacity(arms.len());

                for arm in arms {
                    let arm = &arm.node;
                    let saved_env = self.env.clone();
                    self.bind_pattern(&arm.pattern, &scrut_ty)?;

                    if let Some(guard) = &arm.guard {
                        self.check_guard(guard)?;
                    }

                    let body_ty = self.infer_expr(&arm.body)?;
                    arm_tys.push(body_ty);
                    self.env = saved_env;
                }

                // Join arm body types: when arms return function values
                // with heterogeneous effect rows, the result type's row
                // is the union rather than being pinned to the first arm.
                // For non-function bodies this degrades to pairwise unify.
                let result_ty = self.join_branch_types(&arm_tys, span)?;

                self.check_exhaustiveness(arms, &scrut_ty, span)?;
                Ok(result_ty)
            }

            ExprKind::RecordCreate { name, fields, .. } => {
                let resolved_name = self.resolved_record_type_name(node_id, name);
                let ty = self.infer_record_create(&resolved_name, fields, span)?;
                // Pin the node's record type so a field access directly on the
                // literal (`Rec { ... }.f`) can resolve its record name during
                // elaboration. Without this the field-access lowering can only
                // resolve the field index for fully-constant literals that the
                // optimizer folds away before lowering.
                self.record_type(node_id, &ty);
                Ok(ty)
            }

            ExprKind::AnonRecordCreate { fields, .. } => {
                let ty = self.infer_anon_record_create(fields)?;
                self.record_type(node_id, &ty);
                Ok(ty)
            }

            ExprKind::RecordBuild { record, fields, .. } => {
                self.infer_record_build(node_id, record.as_deref(), fields, span)
            }

            ExprKind::FieldAccess {
                expr: inner, field, ..
            } => {
                let ty = self.infer_field_access(inner, field, span)?;
                self.record_type(node_id, &ty);
                Ok(ty)
            }

            ExprKind::RecordUpdate { record, fields, .. } => {
                self.infer_record_update(record, fields, span)
            }

            ExprKind::EffectCall {
                name, qualifier, ..
            } => {
                let resolved_effect_op = self.resolution.effect_call(node_id).cloned();
                let resolved_qualifier = self
                    .resolution
                    .effect_call(node_id)
                    .map(|resolved| resolved.effect.as_str())
                    .or(qualifier.as_deref())
                    .map(|s| s.to_string());
                let op_sig = self.lookup_effect_op(name, resolved_qualifier.as_deref(), span)?;
                for (trait_name, var_id, extra_types) in &op_sig.constraints {
                    self.trait_state.pending_constraints.push((
                        trait_name.clone(),
                        extra_types.clone(),
                        Type::Var(*var_id),
                        span,
                        node_id,
                    ));
                }

                // Record call site -> handler arm for LSP go-to-def
                if let Some((arm_span, arm_module)) = self
                    .lsp
                    .with_arm_stacks
                    .iter()
                    .rev()
                    .find_map(|map| map.get(name.as_str()))
                {
                    self.lsp
                        .effect_call_targets
                        .insert(span, (*arm_span, arm_module.clone()));
                }

                let effect_name = resolved_effect_op
                    .map(|resolved| resolved.effect)
                    .or_else(|| self.effect_for_op(name, resolved_qualifier.as_deref()));
                let mut performs = op_sig.needs.clone();
                if let Some(effect_name) = &effect_name {
                    let effect_args = self.current_effect_args(effect_name);
                    if let Some(row) = effect_args.last().and_then(super::callback_row_of) {
                        self.head_callback_rows = row.tail_var_ids();
                    }
                    self.lsp.effect_at_node.insert(
                        node_id,
                        super::EffectEntry {
                            name: effect_name.clone(),
                            args: effect_args.clone(),
                        },
                    );
                    performs.effects.push(super::EffectEntry::unnamed(
                        effect_name.clone(),
                        effect_args,
                    ));
                }
                // An operation is typed as a function that performs its effect
                // and its own `needs`, both on the innermost arrow, as for a
                // function signature: the application that saturates it is
                // the one that performs them. So `op!` written as a value is
                // typed like `fun x -> op! x`, and a partial application like
                // the rest of its arrows. An operation without parameters is
                // performed where it is written.
                let mut ty = op_sig.return_type.clone();
                if op_sig.params.is_empty() {
                    self.emit_effects(&performs, span)?;
                }
                for (i, (_, param_ty)) in op_sig.params.iter().rev().enumerate() {
                    let row = if i == 0 {
                        performs.clone()
                    } else {
                        EffectRow::empty()
                    };
                    ty = Type::Fun(Box::new(param_ty.clone()), Box::new(ty), row);
                }
                Ok(ty)
            }

            ExprKind::With {
                expr: inner,
                handler,
                ..
            } => self.infer_with(inner, handler, span, node_id),

            ExprKind::Resume { value, .. } => {
                let val_ty = self.infer_expr(value)?;
                if let Some(expected) = &self.resume_type.clone() {
                    // The resumed value is handed to the operation's call
                    // site: an argument position.
                    self.coerce_at(&val_ty, expected, span, Some(value))?;
                }
                // Resuming runs the rest of the handled computation, the
                // `return` clause and any later arm: it performs their row.
                if let Some(row) = self.resume_effects.clone() {
                    self.emit_effects(&row, span)?;
                }
                if let Some(ret_ty) = &self.resume_return_type.clone() {
                    Ok(ret_ty.clone())
                } else {
                    let ty = self.fresh_var();
                    Ok(ty)
                }
            }

            ExprKind::Tuple { elements, .. } => {
                let tys: Vec<Type> = elements
                    .iter()
                    .map(|e| self.infer_expr(e))
                    .collect::<Result<_, Diagnostic>>()?;
                Ok(Type::Con(
                    super::canonicalize_type_name("Tuple").into(),
                    tys,
                ))
            }

            ExprKind::QualifiedName { module, name, .. } => {
                if name.is_empty() {
                    return Ok(self.fresh_var());
                }
                let key = self.resolved_value_name(node_id, &format!("{}.{}", module, name));
                match self.env.get(&key).cloned() {
                    Some(scheme) => {
                        let (ty, constraints) = self.instantiate(&scheme);
                        let ty =
                            self.note_open_row_reference(name, ty, &constraints, span, node_id);
                        self.note_call_constraint_order(node_id, &constraints);
                        for (trait_name, trait_ty, extra_types) in constraints {
                            self.trait_state.pending_constraints.push((
                                trait_name,
                                extra_types,
                                trait_ty,
                                span,
                                node_id,
                            ));
                        }
                        self.record_type(node_id, &ty);
                        let def_id = self.env.def_id(&key);
                        if let Some(def_id) = def_id {
                            self.record_reference(node_id, span, def_id);
                        }
                        Ok(ty)
                    }
                    None => Err(Diagnostic::error_at(
                        span,
                        format!("unknown qualified name '{}.{}'", module, name),
                    )),
                }
            }

            ExprKind::Do {
                bindings,
                success,
                else_arms,
                ..
            } => {
                let result_ty = self.fresh_var();
                let saved_env = self.env.clone();

                let mut binding_types: Vec<Type> = Vec::new();
                for (pat, expr) in bindings {
                    let expr_ty = self.infer_expr(expr)?;
                    self.bind_pattern(pat, &expr_ty)?;
                    binding_types.push(expr_ty);
                }

                let success_ty = self.infer_expr(success)?;
                self.coerce_expected_first_at(
                    &result_ty,
                    &success_ty,
                    success.span,
                    Some(success),
                )?;

                self.env = saved_env.clone();

                for arm in else_arms {
                    let arm = &arm.node;
                    let arm_saved = self.env.clone();
                    let scrutinee_ty = self.fresh_var();
                    self.bind_pattern(&arm.pattern, &scrutinee_ty)?;
                    // Constrain the scrutinee to one of the binding types so that
                    // payload type variables in the pattern (e.g. `e` in `Err(e)`)
                    // get pinned to the binding's actual error type. Try each
                    // binding type in order; the first that unifies wins. Mixed
                    // bail types are supported because each arm pattern usually
                    // matches exactly one binding's ADT.
                    for binding_ty in &binding_types {
                        let saved_sub = self.sub.clone();
                        if self.unify(&scrutinee_ty, binding_ty).is_ok() {
                            break;
                        }
                        self.sub = saved_sub;
                    }
                    let body_ty = self.infer_expr(&arm.body)?;
                    // Branch result against the `do` expression's type (the
                    // success type, there being no join here).
                    self.coerce_expected_first_at(
                        &result_ty,
                        &body_ty,
                        arm.body.span,
                        Some(&arm.body),
                    )?;
                    self.env = arm_saved;
                }

                self.check_do_exhaustiveness(bindings, &binding_types, else_arms, span)?;
                self.env = saved_env;
                Ok(result_ty)
            }

            ExprKind::Receive {
                arms, after_clause, ..
            } => self.infer_receive(
                arms,
                after_clause.as_ref().map(|(t, b)| (t.as_ref(), b.as_ref())),
                span,
            ),

            ExprKind::Ascription {
                expr: inner,
                type_expr,
                ..
            } => {
                let inferred = self.infer_expr(inner)?;
                let ann_ty = self.coerce_to_annotation(&inferred, type_expr, span, inner)?;
                self.record_type(node_id, &ann_ty);
                Ok(ann_ty)
            }

            ExprKind::HandlerExpr { body } => {
                // Create a synthetic HandlerDef and reuse register_handler
                let synthetic_name = format!("__handler_expr_{}", node_id.0);
                let synthetic_decl = Decl::HandlerDef {
                    id: node_id,
                    doc: vec![],
                    public: false,
                    name: synthetic_name.clone(),
                    name_span: span,
                    body: body.clone(),
                    recovered_arms: vec![],
                    dangling_trivia: vec![],
                    span,
                };
                self.register_handler(&synthetic_decl)?;
                let qualified = self
                    .current_module
                    .as_ref()
                    .map(|module| format!("{module}.{synthetic_name}"));
                for key in std::iter::once(&synthetic_name).chain(qualified.as_ref()) {
                    if let Some(info) = self.handlers.get_mut(key) {
                        info.built = true;
                    }
                }
                // What the arms perform (the `needs {X}` they declare, and
                // what their bodies perform) is in the value's type
                // (`Handler E needs {X}`), and is provided by the `with` that
                // installs it, not here.
                if let Some(info) = self.handlers.get(&synthetic_name) {
                    self.check_handler_value(node_id, info, "this handler", span)?;
                }
                let scheme = self.env.get(&synthetic_name).unwrap();
                let ty = scheme.ty.clone();
                self.record_type(node_id, &ty);
                Ok(ty)
            }

            ExprKind::BitString { segments } => {
                for seg in segments {
                    let val_ty = self.infer_expr(&seg.value)?;
                    // Determine expected type based on specifiers
                    let has_spec = |s: &crate::ast::BitSegSpec| seg.specs.contains(s);
                    let expected = if has_spec(&crate::ast::BitSegSpec::Float) {
                        Type::float()
                    } else if has_spec(&crate::ast::BitSegSpec::Binary) {
                        Type::con("BitString")
                    } else if has_spec(&crate::ast::BitSegSpec::Utf8) {
                        Type::int()
                    } else {
                        // Default or explicit /integer: check for string literal sugar
                        match &seg.value.kind {
                            ExprKind::Lit {
                                value: Lit::String(..),
                                ..
                            } => Type::string(),
                            _ => Type::int(),
                        }
                    };
                    self.unify_at(&val_ty, &expected, seg.span)?;
                    if let Some(size) = &seg.size {
                        let size_ty = self.infer_expr(size)?;
                        self.unify_at(&size_ty, &Type::int(), size.span)?;
                    }
                }
                let ty = Type::con("BitString");
                self.record_type(node_id, &ty);
                Ok(ty)
            }

            ExprKind::DictMethodAccess { .. }
            | ExprKind::DictSuperAccess { .. }
            | ExprKind::DictRef { .. }
            | ExprKind::ForeignCall { .. } => {
                unreachable!("elaboration-only construct in typechecker")
            }

            ExprKind::Pipe { .. }
            | ExprKind::BinOpChain { .. }
            | ExprKind::PipeBack { .. }
            | ExprKind::ComposeForward { .. }
            | ExprKind::Cons { .. }
            | ExprKind::ListLit { .. }
            | ExprKind::StringInterp { .. }
            | ExprKind::ListComprehension { .. } => {
                unreachable!("surface syntax should be desugared before typechecking")
            }
        }
    }

    /// Check that a guard expression is a pure Bool.
    ///
    /// Every guard position goes through here: `case` and `receive` arms,
    /// top-level function clauses and local (`let`) function clauses.
    ///
    /// The guard is inferred under its own effect accumulator and the row it
    /// accumulates must be the empty row:
    ///
    /// - a named effect in it (a direct `op!`, or a call to a function or
    ///   function value that needs one) is an error;
    /// - an open tail that is a row variable of an enclosing declared
    ///   signature (`..e`, or the row of an open-row trait method on a
    ///   where-bound type) is an error, since the caller chooses what it
    ///   holds;
    /// - any other open tail is an inference variable, and is bound to the
    ///   empty row, so whatever the guard called is pure from here on (an
    ///   unannotated parameter called in a guard gets a pure function type).
    pub(crate) fn check_guard(&mut self, guard: &Expr) -> Result<(), Diagnostic> {
        if let Some(span) = super::find_effect_call(guard) {
            return Err(Diagnostic::error_at(
                span,
                "Effect calls are not allowed in guard expressions".to_string(),
            ));
        }
        let saved = self.save_effects();
        let inferred = self.infer_expr(guard);
        let guard_effs = self.restore_effects(saved);
        let guard_ty = inferred?;
        self.unify_at(&guard_ty, &Type::bool(), guard.span)?;

        let row = self.normalize_row_at(&guard_effs, guard.span)?;
        let mut found: Vec<String> = row
            .effects
            .iter()
            .map(|e| self.prettify_effect_entry(e))
            .collect();
        found.sort();
        let tails = row.tail_var_ids();
        let mut rigid: Vec<String> = tails
            .iter()
            .filter_map(|tail| self.rigid_row_var_for(*tail))
            .map(|r| format!("..{}", r.name))
            .collect();
        rigid.sort();
        rigid.dedup();
        found.extend(rigid);
        if !found.is_empty() {
            return Err(Diagnostic::error_at(
                guard.span,
                format!(
                    "Effect calls are not allowed in guard expressions: this guard needs {{{}}}",
                    found.join(", ")
                ),
            ));
        }
        // What is left is inference variables: close them.
        for tail in tails {
            self.bind_row_checked(tail, EffectRow::empty())
                .map_err(|e| e.with_span(guard.span))?;
        }
        Ok(())
    }

    /// The effect instantiations a lambda's body starts with: the enclosing
    /// body's, except the callback rows. A perform inside the lambda passes
    /// callbacks of its own, which the lambda's type carries; when the
    /// lambda is itself such a callback, sharing the row would make it
    /// contain itself.
    fn lambda_effect_cache(
        &self,
        cache: &std::collections::HashMap<String, std::collections::HashMap<u32, Type>>,
    ) -> std::collections::HashMap<String, std::collections::HashMap<u32, Type>> {
        cache
            .iter()
            .map(|(effect, mapping)| {
                let mut mapping = mapping.clone();
                if let Some(row) = self.effects.get(effect).and_then(|info| info.callback_row) {
                    mapping.remove(&row);
                }
                (effect.clone(), mapping)
            })
            .collect()
    }

    fn infer_lambda(&mut self, params: &[Pat], body: &Expr) -> Result<Type, Diagnostic> {
        let saved_env = self.env.clone();
        let saved_cache = self.effect_meta.type_param_cache.clone();
        self.effect_meta.type_param_cache = self.lambda_effect_cache(&saved_cache);

        let mut param_types = Vec::new();
        for pat in params {
            let ty = self.fresh_var();
            self.bind_pattern(pat, &ty)?;
            param_types.push(ty);
        }

        // Isolate body effects
        let saved_effs = self.save_effects();
        let body_ty = self.infer_expr(body)?;
        let body_effs = self.restore_effects(saved_effs);
        let body_effs = self.normalize_row_at(&body_effs, body.span)?;
        self.env = saved_env;
        self.effect_meta.type_param_cache = saved_cache;

        // SPIKE: a closure is a value — defining it performs nothing. Its
        // effects live in the arrow type and are realized only when it is
        // applied. (Was: self.emit_effects(&body_effs), which leaked them.)
        Ok(curried_lambda_type(param_types, body_ty, body_effs))
    }

    fn infer_lambda_against(
        &mut self,
        params: &[Pat],
        body: &Expr,
        expected_ty: &Type,
    ) -> Result<Option<Type>, Diagnostic> {
        let mut current = self.sub.apply(expected_ty);
        let mut param_types = Vec::with_capacity(params.len());

        for _ in params {
            match current {
                Type::Fun(param_ty, ret_ty, _) => {
                    param_types.push(*param_ty);
                    current = *ret_ty;
                }
                _ => return Ok(None),
            }
        }

        let expected_body_ty = current;
        let saved_env = self.env.clone();
        let saved_cache = self.effect_meta.type_param_cache.clone();
        self.effect_meta.type_param_cache = self.lambda_effect_cache(&saved_cache);

        for (pat, param_ty) in params.iter().zip(param_types.iter()) {
            self.bind_pattern(pat, param_ty)?;
        }

        let saved_effs = self.save_effects();
        let body_ty = self.infer_expr(body)?;
        let body_effs = self.restore_effects(saved_effs);
        let body_effs = self.normalize_row_at(&body_effs, body.span)?;
        // Return position of the lambda.
        self.coerce_at(&body_ty, &expected_body_ty, body.span, Some(body))?;
        self.env = saved_env;
        self.effect_meta.type_param_cache = saved_cache;

        // SPIKE: see infer_lambda — closures don't perform effects at definition.
        Ok(Some(curried_lambda_type(param_types, body_ty, body_effs)))
    }

    fn infer_app_chain_with_expected(
        &mut self,
        expr: &Expr,
        expected_result: Option<&Type>,
    ) -> Result<Type, Diagnostic> {
        // Desugared list literals (`Cons e1 (Cons e2 ... Nil)`) need row
        // widening across elements: a list of heterogeneous-effect functions
        // should produce `List (T needs {union of element rows})`, not pin
        // the row to the first element. Detect the spine here and route
        // through a join-aware path; everything else falls through to the
        // existing pairwise unification chain.
        if let Some(elements) = collect_list_literal_elements(expr) {
            return self.infer_list_literal_spine(expr, &elements, expected_result);
        }

        let mut args = Vec::new();
        let mut apps = Vec::new();
        let head = collect_app_spine(expr, &mut args, &mut apps);
        // Variables allocated while inferring the head are the ones its
        // scheme was instantiated with (see `emit_applied_arrow_effects`).
        let head_vars_start = self.next_var;
        self.call_head = Some((head.id, args.len()));
        self.head_callback_rows.clear();
        let head_result = self.infer_expr(head);
        self.call_head = None;
        let head_callback_rows = std::mem::take(&mut self.head_callback_rows);
        let head_ty = head_result?;
        let head_vars = head_vars_start..self.next_var;
        // The callee's row variables take what its arguments perform by
        // inclusion while they are checked (`Checker::call_rows`), so two
        // callbacks sharing `..r` may perform different effects, in any
        // order: a pure one does not fix `..r` to the empty row.
        let outer_call_rows = self.call_rows.clone();
        let mut own_rows = Vec::new();
        collect_row_tail_vars(&self.sub.apply(&head_ty), &mut own_rows);
        own_rows.retain(|id| head_vars.contains(id));
        own_rows.extend(head_callback_rows);
        self.call_rows.extend(own_rows.iter().copied());
        let result = self.infer_app_spine(
            expr,
            expected_result,
            head,
            &args,
            &apps,
            head_ty,
            head_vars,
        );
        let own: Vec<u32> = self
            .call_rows
            .difference(&outer_call_rows)
            .copied()
            .collect();
        self.call_rows = outer_call_rows;
        let ty = result?;
        self.close_call_rows(&own, &ty, expr.span)?;
        Ok(ty)
    }

    /// Close to the empty row what is left of a callee's row variables once
    /// its call has been checked (`Checker::call_rows`): nothing more can be
    /// added to them, unless the call's type or the environment still holds
    /// them (a partial application, a callback taken from a parameter).
    fn close_call_rows(&mut self, own: &[u32], ty: &Type, span: Span) -> Result<(), Diagnostic> {
        let open: Vec<u32> = own
            .iter()
            .copied()
            .filter(|&id| {
                self.sub
                    .apply_effect_row(&EffectRow {
                        effects: vec![],
                        tails: vec![Type::Var(id)],
                    })
                    .tail_var_ids()
                    .contains(&id)
            })
            .collect();
        if open.is_empty() {
            return Ok(());
        }
        let mut held = Vec::new();
        super::collect_free_vars(&self.sub.apply(ty), &mut held);
        // The callback rows of the effects performed so far (`Twice {..r}`)
        // stay open: a later perform of the effect in the same function adds
        // its callback's effects to the row.
        for entry in &self.sub.apply_effect_row(&self.effect_row).effects {
            if let Some(row) = entry.args.last().and_then(super::callback_row_of) {
                held.extend(row.tail_var_ids());
            }
        }
        let env_vars = self.env.free_vars(&self.sub);
        for id in open {
            if !held.contains(&id) && !env_vars.contains(&id) {
                self.bind_row_checked(id, EffectRow::empty())
                    .map_err(|e| e.with_span(span))?;
            }
        }
        Ok(())
    }

    /// Close what is left open of the callback rows in `row` (`Twice {Ask,
    /// ..t}`) once nothing more can be added to them: the performs that
    /// share them have all been checked. A row variable of a signature, or
    /// one the environment or `ty` still holds, is left alone.
    pub(crate) fn close_callback_rows(
        &mut self,
        row: &EffectRow,
        ty: Option<&Type>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let row = self.sub.apply_effect_row(row);
        let mut tails = Vec::new();
        for entry in &row.effects {
            if let Some(callbacks) = super::entry_callback_row(entry) {
                tails.extend(callbacks.tail_var_ids());
            }
        }
        if tails.is_empty() {
            return Ok(());
        }
        let mut held = Vec::new();
        if let Some(ty) = ty {
            super::collect_free_vars(&self.sub.apply(ty), &mut held);
        }
        let env_vars = self.env.free_vars(&self.sub);
        for id in tails {
            if held.contains(&id)
                || env_vars.contains(&id)
                || self.is_rigid_tail(id)
                || self.slack_rows.contains_key(&id)
                || self.sub.row_map.contains_key(&id)
            {
                continue;
            }
            self.bind_row_checked(id, EffectRow::empty())
                .map_err(|e| e.with_span(span))?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_app_spine<'e>(
        &mut self,
        expr: &'e Expr,
        expected_result: Option<&Type>,
        head: &'e Expr,
        args: &[&'e Expr],
        apps: &[&'e Expr],
        head_ty: Type,
        head_vars: std::ops::Range<u32>,
    ) -> Result<Type, Diagnostic> {
        let mut current_ty = head_ty.clone();
        let mut deferred = Vec::<DeferredLambda<'e>>::new();

        // Effects performed by the saturated call must be emitted *after* every
        // deferred lambda argument has been inferred: a deferred lambda binds the
        // HOF's open effect row (`..e`), and that binding isn't visible until its
        // body is checked below. Emitting at the saturating arg inside this loop
        // would read an unbound row and silently drop the callback's effects
        // (e.g. `flat_map (fun x -> risky x) xs` where the list is the saturating
        // arg). So we record the arrows the spine applies, validate every
        // callback argument, then emit once at the end.
        //
        // Every applied arrow performs its own row, not only the last one: a
        // function may return a function (`Unit -> (Int -> Int) needs {E}`
        // performs E when applied to `()`, though the result is a function).
        // Curried signatures put their `needs` on the innermost arrow, so
        // the other arrows of an ordinary call have empty rows.
        let mut applied_arrows: Vec<Type> = Vec::new();
        let mut saturated = false;

        for (idx, (arg, app_expr)) in args.iter().zip(apps.iter()).enumerate() {
            let callee_ty = current_ty.clone();
            let (param_ty, ret_ty) =
                self.expect_function_type_for_app(&callee_ty, app_expr.span, app_expr)?;
            let resolved_param = self.sub.apply(&param_ty);
            let is_last = idx + 1 == args.len();
            let saturates = is_last && !matches!(self.sub.apply(&ret_ty), Type::Fun(_, _, _));

            if let ExprKind::Lambda { params, body } = &arg.kind
                && matches!(resolved_param, Type::Fun(_, _, _))
            {
                deferred.push(DeferredLambda {
                    arg_expr: arg,
                    params,
                    body,
                    param_ty: param_ty.clone(),
                });
                self.record_type(app_expr.id, &ret_ty);
                self.record_expr_type(app_expr.id, &ret_ty);
                current_ty = ret_ty;
                applied_arrows.push(callee_ty);
                saturated |= saturates;
                continue;
            }

            let arg_ty = self.infer_arg_against(arg, &param_ty)?;
            let arg_ty_pre = arg_ty.clone();
            self.unify_arg_with_param(arg, &arg_ty, &arg_ty_pre, &param_ty)?;
            self.record_type(app_expr.id, &ret_ty);
            self.record_expr_type(app_expr.id, &ret_ty);
            current_ty = ret_ty.clone();
            applied_arrows.push(callee_ty);
            saturated |= saturates;
        }

        if let Some(expected_result) = expected_result {
            self.coerce_at(&current_ty, expected_result, expr.span, Some(expr))?;
        }

        for deferred_lambda in deferred {
            let expected_param = self.sub.apply(&deferred_lambda.param_ty);
            let arg_ty = match self.infer_lambda_against(
                deferred_lambda.params,
                deferred_lambda.body,
                &expected_param,
            )? {
                Some(ty) => ty,
                None => self.infer_expr(deferred_lambda.arg_expr)?,
            };
            let arg_ty_pre = arg_ty.clone();
            self.unify_arg_with_param(
                deferred_lambda.arg_expr,
                &arg_ty,
                &arg_ty_pre,
                &deferred_lambda.param_ty,
            )?;
            // Deferred lambdas are inferred only after the whole application
            // spine has constrained the HOF's row variables. Preserve their
            // resolved call-site type for codegen just like the eager
            // `infer_arg_against` path does. Effect-operation lowering needs
            // this to specialize a generic callback requirement such as
            // `Abort e` to the concrete `Abort String` supplied here.
            let resolved_arg_ty = self.sub.apply(&arg_ty);
            self.record_type(deferred_lambda.arg_expr.id, &resolved_arg_ty);
            // `infer_lambda_against` does not go through `infer_expr`, so the
            // lambda node itself is recorded here. (When it fell back to
            // `infer_expr` this rewrites the same type.)
            self.record_expr_type(deferred_lambda.arg_expr.id, &arg_ty);
        }

        // The arguments may have decided the impl behind an open-row trait
        // method passed as a value; its effects belong on that value's arrow
        // before this call's row is read.
        self.resolve_open_row_refs(super::open_row_refs::OpenRowFinish::Keep);

        // Now that deferred lambdas have bound any open effect rows, emit
        // what the applied arrows perform.
        for callee_ty in &applied_arrows {
            self.emit_applied_arrow_effects(callee_ty, &head_ty, head_vars.clone(), expr.span)?;
        }
        if saturated {
            self.emit_concrete_trait_impl_effects(head)?;
        }

        if let ExprKind::Var { name, .. } = &head.kind
            && let Some(info) = self.handler_funs.get(name)
        {
            self.check_handler_value(
                expr.id,
                info,
                &format!("the handler `{name}` returns"),
                expr.span,
            )?;
        }

        Ok(current_ty)
    }

    /// Infer a desugared list literal spine `Cons e1 (Cons e2 ... Nil)`
    /// using the row-joining path. Element types are joined via
    /// `join_branch_types`, which widens effect rows across heterogeneous
    /// elements (the whole point of this code path). The resulting `List`
    /// type is then unified against the expected result, if any.
    ///
    /// Records types for each `App` and constructor node in the spine so
    /// LSP type-at-span / hover queries still find them, and threads the
    /// joined element type back to each `Cons` instantiation so trait
    /// constraints and type-arg unifications come out consistent.
    ///
    /// Absorbs effects declared on the joined element type, mirroring the
    /// call-site half of HOF absorption that the pairwise Cons chain
    /// performs at each element.
    /// Without this, effects emitted by element-defining lambdas (which
    /// propagate to the enclosing scope on lambda inference) would leak
    /// into the enclosing function's body effect row.
    fn infer_list_literal_spine(
        &mut self,
        expr: &Expr,
        elements: &[&Expr],
        expected_result: Option<&Type>,
    ) -> Result<Type, Diagnostic> {
        let mut elem_tys: Vec<Type> = Vec::with_capacity(elements.len());
        for elem in elements {
            elem_tys.push(self.infer_expr(elem)?);
        }

        let joined_elem = self.join_branch_types(&elem_tys, expr.span)?;

        // SPIKE: no element-effect absorption (closures no longer leak at
        // definition, so list elements that are effectful closures contribute
        // nothing to the ambient row just by being listed).

        let list_ty = Type::Con(
            super::canonicalize_type_name("List").into(),
            vec![joined_elem.clone()],
        );
        // Type of a partially-applied Cons after its first arg:
        // `List joined -> List joined`. The result is always pure.
        let cons_partial_ty = Type::Fun(
            Box::new(list_ty.clone()),
            Box::new(list_ty.clone()),
            EffectRow::empty(),
        );
        // Type of a fully-instantiated Cons: `joined -> List joined -> List joined`.
        let cons_full_ty = Type::Fun(
            Box::new(joined_elem.clone()),
            Box::new(cons_partial_ty.clone()),
            EffectRow::empty(),
        );

        let mut current = expr;
        loop {
            let ExprKind::App {
                func: outer,
                arg: tail,
            } = &current.kind
            else {
                break;
            };
            let ExprKind::App { func: inner, .. } = &outer.kind else {
                break;
            };
            // Infer the Cons constructor for its LSP side effects (references,
            // type recording on the constructor node), then constrain it to
            // the joined Cons shape.
            let cons_ty = self.infer_expr(inner)?;
            self.unify_at(&cons_ty, &cons_full_ty, inner.span)?;
            self.record_type(outer.id, &cons_partial_ty);
            self.record_type(current.id, &list_ty);
            self.record_expr_type(outer.id, &cons_partial_ty);
            self.record_expr_type(current.id, &list_ty);

            match &tail.kind {
                ExprKind::Constructor { .. } => {
                    // Nil terminator: must have type `List joined`.
                    let nil_ty = self.infer_expr(tail)?;
                    self.unify_at(&nil_ty, &list_ty, tail.span)?;
                    break;
                }
                ExprKind::App { .. } => {
                    current = tail.as_ref();
                }
                _ => break,
            }
        }

        if let Some(expected) = expected_result {
            self.coerce_at(&list_ty, expected, expr.span, Some(expr))?;
        }

        Ok(list_ty)
    }

    pub(crate) fn infer_expr_against(
        &mut self,
        expr: &Expr,
        expected: &Type,
    ) -> Result<Type, Diagnostic> {
        let ty = self.infer_expr_against_inner(expr, expected)?;
        self.record_expr_type(expr.id, &ty);
        Ok(ty)
    }

    fn infer_expr_against_inner(
        &mut self,
        expr: &Expr,
        expected: &Type,
    ) -> Result<Type, Diagnostic> {
        match &expr.kind {
            ExprKind::App { .. } => self.infer_app_chain_with_expected(expr, Some(expected)),
            ExprKind::Lambda { params, body } => {
                let resolved_expected = self.sub.apply(expected);
                if matches!(resolved_expected, Type::Fun(_, _, _))
                    && let Some(ty) = self.infer_lambda_against(params, body, &resolved_expected)?
                {
                    self.record_type(expr.id, &ty);
                    return Ok(ty);
                }
                let ty = self.infer_expr(expr)?;
                self.coerce_at(&ty, expected, expr.span, Some(expr))?;
                Ok(ty)
            }
            _ => {
                let ty = self.infer_expr(expr)?;
                self.coerce_at(&ty, expected, expr.span, Some(expr))?;
                Ok(ty)
            }
        }
    }

    fn infer_arg_against(&mut self, arg: &Expr, expected_param: &Type) -> Result<Type, Diagnostic> {
        let ty = self.infer_arg_against_inner(arg, expected_param)?;
        self.record_expr_type(arg.id, &ty);
        Ok(ty)
    }

    fn infer_arg_against_inner(
        &mut self,
        arg: &Expr,
        expected_param: &Type,
    ) -> Result<Type, Diagnostic> {
        match &arg.kind {
            ExprKind::Lambda { params, body } => {
                let resolved_param = self.sub.apply(expected_param);
                if matches!(resolved_param, Type::Fun(_, _, _)) {
                    match self.infer_lambda_against(params, body, &resolved_param)? {
                        Some(ty) => {
                            self.record_type(arg.id, &ty);
                            Ok(ty)
                        }
                        None => self.infer_expr(arg),
                    }
                } else {
                    self.infer_expr(arg)
                }
            }
            // For tuples and anonymous records passed to a function whose
            // parameter type carries row variables shared across multiple
            // positions, pre-widen those shared variables to the union of
            // the actual element rows. Without this, pairwise unification
            // pins the shared var to the first element's row and rejects
            // the rest. Falls back to normal inference when the expected
            // shape doesn't match.
            ExprKind::Tuple { elements, .. } => {
                if let Some(ty) =
                    self.try_infer_tuple_against(elements, expected_param, arg.span)?
                {
                    self.record_type(arg.id, &ty);
                    Ok(ty)
                } else {
                    self.infer_expr(arg)
                }
            }
            ExprKind::AnonRecordCreate { fields, .. } => {
                if let Some(ty) =
                    self.try_infer_anon_record_against(fields, expected_param, arg.span)?
                {
                    self.record_type(arg.id, &ty);
                    Ok(ty)
                } else {
                    self.infer_expr(arg)
                }
            }
            _ => self.infer_expr(arg),
        }
    }

    /// Tuple inference against an expected tuple type, with shared-row-var
    /// pre-widening. Returns `None` when the expected isn't a tuple of
    /// matching arity (caller falls back to plain `infer_expr`).
    fn try_infer_tuple_against(
        &mut self,
        elements: &[Expr],
        expected: &Type,
        span: Span,
    ) -> Result<Option<Type>, Diagnostic> {
        let resolved = self.sub.apply(expected);
        let Type::Con(name, expected_elem_tys) = &resolved else {
            return Ok(None);
        };
        if super::bare_type_name(name) != "Tuple" || expected_elem_tys.len() != elements.len() {
            return Ok(None);
        }

        let mut actual_tys: Vec<Type> = Vec::with_capacity(elements.len());
        for elem in elements {
            actual_tys.push(self.infer_expr(elem)?);
        }
        self.prewiden_shared_rows(&actual_tys, expected_elem_tys, span)?;
        Ok(Some(Type::Con(
            super::canonicalize_type_name("Tuple").into(),
            actual_tys,
        )))
    }

    /// Anonymous-record inference against an expected anonymous-record
    /// type, with shared-row-var pre-widening. Returns `None` when the
    /// expected isn't a matching `Type::Record` or fields don't line up
    /// (caller falls back to plain `infer_expr`).
    ///
    /// Anonymous record types use sorted-by-name field order canonically;
    /// element positions are taken from the expected type's order.
    fn try_infer_anon_record_against(
        &mut self,
        fields: &[(String, Span, Expr)],
        expected: &Type,
        span: Span,
    ) -> Result<Option<Type>, Diagnostic> {
        let resolved = self.sub.apply(expected);
        let Type::Record(expected_fields) = &resolved else {
            return Ok(None);
        };
        if expected_fields.len() != fields.len() {
            return Ok(None);
        }

        // Index actual fields by name for positional matching.
        let field_map: std::collections::HashMap<&str, &Expr> = fields
            .iter()
            .map(|(name, _, expr)| (name.as_str(), expr))
            .collect();

        let mut actual_tys: Vec<Type> = Vec::with_capacity(expected_fields.len());
        let mut expected_pos_tys: Vec<Type> = Vec::with_capacity(expected_fields.len());
        for (fname, expected_ty) in expected_fields {
            let Some(fexpr) = field_map.get(fname.as_str()) else {
                return Ok(None);
            };
            actual_tys.push(self.infer_expr(fexpr)?);
            expected_pos_tys.push(expected_ty.clone());
        }
        self.prewiden_shared_rows(&actual_tys, &expected_pos_tys, span)?;

        let typed_fields: Vec<(String, Type)> = expected_fields
            .iter()
            .map(|(n, _)| n.clone())
            .zip(actual_tys)
            .collect();
        Ok(Some(Type::Record(typed_fields)))
    }

    fn expect_function_type_for_app(
        &mut self,
        callee_ty: &Type,
        span: Span,
        app_expr: &Expr,
    ) -> Result<(Type, Type), Diagnostic> {
        let resolved = self.sub.apply(callee_ty);
        match resolved {
            Type::Fun(param_ty, ret_ty, _) => Ok((*param_ty, *ret_ty)),
            _ => {
                let param_ty = self.fresh_var();
                let ret_ty = self.fresh_var();
                let eff_row_var = self.fresh_var();
                if self
                    .unify_at(
                        callee_ty,
                        &Type::Fun(
                            Box::new(param_ty.clone()),
                            Box::new(ret_ty.clone()),
                            EffectRow {
                                effects: vec![],
                                tails: vec![eff_row_var],
                            },
                        ),
                        span,
                    )
                    .is_err()
                {
                    let resolved = self.sub.apply(callee_ty);
                    let display = self.prettify_type(&resolved);
                    let func_span = match &app_expr.kind {
                        ExprKind::App { func, .. } => func.span,
                        _ => span,
                    };
                    return Err(Diagnostic::error_at(
                        func_span,
                        format!("{} is not a function", display),
                    ));
                }
                Ok((param_ty, ret_ty))
            }
        }
    }

    /// Unify a direct call argument with the parameter it is passed to. A
    /// coercion position: the argument's effect row may be a subset of the
    /// parameter's.
    fn unify_arg_with_param(
        &mut self,
        arg: &Expr,
        arg_ty: &Type,
        arg_ty_pre: &Type,
        param_ty: &Type,
    ) -> Result<(), Diagnostic> {
        let arg_span = arg.span;
        if let Err(orig) = self.coerce_at(arg_ty, param_ty, arg_span, Some(arg)) {
            // Preserve specific, actionable row-ambiguity errors (e.g. an
            // argument forcing a named effect into one of several open tails)
            // rather than collapsing them into a generic type mismatch.
            if orig.message.contains("ambiguous effect row")
                || orig.message.contains(super::unify::FAMILY_CONFLICT_MARKER)
                || orig.message.starts_with(super::unify::ROW_RULE_MARKER)
            {
                return Err(orig);
            }
            return Err(Diagnostic::error_at(
                arg_span,
                self.format_type_mismatch(&self.sub.apply(param_ty), arg_ty_pre),
            ));
        }
        Ok(())
    }

    /// Applying an arrow performs its row: its named effects and whatever
    /// its still-open tails stand for.
    ///
    /// One kind of tail stands for nothing. A signature may be open without
    /// tying its row variable to any argument
    /// (`fun f : Unit -> Int needs {Log, ..r}`). Each call instantiates that
    /// variable afresh and nothing can ever bind it, so the call performs
    /// no more than the named effects. Such a tail (allocated when the head
    /// was instantiated, `head_vars`, and absent from every parameter type
    /// of `head_ty`) is not emitted; emitting it would leave the enclosing
    /// function with an open row of its own.
    fn emit_applied_arrow_effects(
        &mut self,
        callee_ty: &Type,
        head_ty: &Type,
        head_vars: std::ops::Range<u32>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let resolved_func = self.sub.apply(callee_ty);
        if let Type::Fun(_, _, row) = &resolved_func {
            let mut applied_row = self.normalize_row_at(row, span)?;
            if !applied_row.tails.is_empty() && !head_vars.is_empty() {
                let mut param_vars = Vec::new();
                let mut current = self.sub.apply(head_ty);
                while let Type::Fun(param, ret, _) = current {
                    super::collect_free_vars(&param, &mut param_vars);
                    current = *ret;
                }
                applied_row.tails.retain(|tail| match tail {
                    Type::Var(id) => !head_vars.contains(id) || param_vars.contains(id),
                    _ => true,
                });
            }
            self.emit_effects(&applied_row, span)?;
        }
        Ok(())
    }

    /// Trait-effect propagation (the bugfix): when a saturated call's head
    /// carries trait constraints whose self type has resolved to a concrete
    /// `Type::Con`, emit the selected impl's effects into the caller's row.
    ///
    /// Without this, effects declared on an impl are checked locally against the
    /// method body but never reach the caller — a concrete `foo 42` whose `Foo
    /// Int` impl needs `Config` would type-check as pure, then hit an unhandled
    /// effect at runtime. Emitting here (at the call site, during inference)
    /// routes through the normal accumulator, so `with` subtraction and the
    /// handler-necessity check see it.
    ///
    /// Per-method precision: if the head names a method of the constrained trait
    /// (a direct trait-method call), only that method's effects are emitted, so
    /// a pure sibling of an effectful impl stays pure. Otherwise (a where-bound
    /// function whose internal method use isn't visible from the signature yet),
    /// the union of the impl's method effects is emitted. The precise
    /// per-constraint row variable that would replace the union is Phase B
    /// (see docs/planning/effect-polymorphic-traits.md).
    fn emit_concrete_trait_impl_effects(&mut self, head: &Expr) -> Result<(), Diagnostic> {
        let head_id = head.id;
        // Bare method name from the head, for per-method precision on direct
        // trait-method calls (`foo 42` → "foo").
        let head_method: Option<String> = match &head.kind {
            ExprKind::Var { name, .. } => Some(name.rsplit('.').next().unwrap_or(name).to_string()),
            _ => None,
        };
        // Constraints recorded for this call head (cloned to drop the borrow).
        let constraints: Vec<(String, Type)> = self
            .trait_state
            .pending_constraints
            .iter()
            .filter(|(_, _, _, _, nid)| *nid == head_id)
            .map(|(trait_name, _extra, self_ty, _, _)| (trait_name.clone(), self_ty.clone()))
            .collect();
        for (trait_name, self_ty) in constraints {
            let resolved = self.sub.apply(&self_ty);
            // Abstract self (a where-bound type variable): the impl's concrete
            // effects are unknowable here. For an *open-row* trait method, surface
            // the constraint's effects as the row variable `..a` (the type var's
            // own id) and require the enclosing function to forward it. This is
            // the open-row analog of the concrete-discharge case below; closed and
            // pure trait methods propagate (or don't) through the normal type row,
            // so they are left untouched. See
            // docs/planning/effect-polymorphic-traits.md.
            if let Type::Var(var_id) = &resolved {
                if self.trait_call_forwards_open_row(&trait_name, head_method.as_deref()) {
                    let tail = Type::Var(*var_id);
                    if !self.effect_row.tails.iter().any(|t| t == &tail) {
                        self.effect_row.tails.push(tail);
                    }
                    self.trait_forward_row_vars
                        .entry(*var_id)
                        .or_insert_with(|| trait_name.clone());
                }
                continue;
            }
            let Type::Con(type_name, args) = &resolved else {
                continue;
            };
            // Concrete discharge: the selected impl's effects for the method
            // called (or, for a where-bound function, for the trait's
            // open-row methods). See `open_row_impl_effects`.
            let Some(entries) = self.open_row_impl_effects(
                &trait_name,
                type_name,
                args.len(),
                head_method.as_deref(),
            ) else {
                continue;
            };
            for entry in entries {
                self.emit_effect(entry.name, entry.args, head.span)?;
            }
        }
        Ok(())
    }

    /// Whether a call carrying a constraint on `trait_name` forwards an open
    /// effect row (`..a`) when its `self` is abstract. Per-method precision for
    /// direct trait-method calls: only the named method's open-row-ness counts,
    /// so a pure sibling of an open-row method does not force forwarding. For a
    /// where-bound function call (the head is not a trait method), fall back to
    /// the per-trait union: any open-row method in the trait forwards. A trait
    /// with no open-row method (e.g. `Show`/`Eq`) never forwards.
    fn trait_call_forwards_open_row(&self, trait_name: &str, head_method: Option<&str>) -> bool {
        let Some(info) = self.trait_state.traits.get(trait_name) else {
            return false;
        };
        match head_method {
            Some(m) if info.methods.iter().any(|tm| tm.name == m) => info
                .methods
                .iter()
                .any(|tm| tm.name == m && tm.effect_sig.is_open_row),
            _ => info.methods.iter().any(|tm| tm.effect_sig.is_open_row),
        }
    }

    fn infer_receive(
        &mut self,
        arms: &[Annotated<CaseArm>],
        after_clause: Option<(&Expr, &Expr)>,
        span: Span,
    ) -> Result<Type, Diagnostic> {
        let msg_ty = match (
            self.effect_meta.type_param_cache.get("Std.Actor.Actor"),
            self.effects.get("Std.Actor.Actor"),
        ) {
            (Some(cache), Some(info)) => {
                let param_id = info.type_params.first().ok_or_else(|| {
                    Diagnostic::error_at(span, "Actor effect has no type parameter".to_string())
                })?;
                cache
                    .get(param_id)
                    .cloned()
                    .unwrap_or_else(|| self.fresh_var())
            }
            _ => {
                return Err(Diagnostic::error_at(
                    span,
                    "receive requires the Actor effect (declare `needs {Actor MsgType}`)"
                        .to_string(),
                ));
            }
        };

        let result_ty = self.fresh_var();

        for arm in arms {
            let arm = &arm.node;
            let saved_env = self.env.clone();

            if let Pat::Constructor {
                name,
                args,
                span: pat_span,
                ..
            } = &arm.pattern
                && matches!(name.as_str(), "Down" | "Exit")
            {
                if args.len() != 2 {
                    return Err(Diagnostic::error_at(
                        *pat_span,
                        format!(
                            "{} pattern requires exactly 2 arguments: {}(pid, reason)",
                            name, name
                        ),
                    ));
                }
                let msg_var = self.fresh_var();
                let pid_ty = Type::Con(super::canonicalize_type_name("Pid").into(), vec![msg_var]);
                self.bind_pattern(&args[0], &pid_ty)?;
                self.bind_pattern(
                    &args[1],
                    &Type::Con(super::canonicalize_type_name("ExitReason").into(), vec![]),
                )?;
            } else {
                self.bind_pattern(&arm.pattern, &msg_ty)?;
            }

            if let Some(guard) = &arm.guard {
                self.check_guard(guard)?;
            }

            // Arm body effects accumulate on self.effect_row automatically
            let body_ty = self.infer_expr(&arm.body)?;
            self.coerce_expected_first_at(&result_ty, &body_ty, arm.body.span, Some(&arm.body))?;
            self.env = saved_env;
        }

        if let Some((timeout, body)) = after_clause {
            let timeout_ty = self.infer_expr(timeout)?;
            self.unify_at(&timeout_ty, &Type::int(), timeout.span)?;
            let body_ty = self.infer_expr(body)?;
            self.coerce_expected_first_at(&result_ty, &body_ty, body.span, Some(body))?;
        }

        self.emit_effect(
            "Std.Actor.Actor".to_string(),
            vec![self.sub.apply(&msg_ty)],
            span,
        )?;
        Ok(result_ty)
    }

    /// Extract HandlerInfo from a handle binding's RHS expression.
    /// Handles direct variable references, if/else conditionals, and handler expressions.
    pub(crate) fn extract_handler_info(&self, expr: &Expr) -> Option<super::HandlerInfo> {
        fn applied_fun_name(expr: &Expr) -> Option<&str> {
            match &expr.kind {
                ExprKind::Var { name, .. } => Some(name.as_str()),
                ExprKind::App { func, .. } => applied_fun_name(func),
                _ => None,
            }
        }
        match &expr.kind {
            ExprKind::Var { name } => self.handlers.get(name).cloned(),
            ExprKind::App { .. } => {
                applied_fun_name(expr).and_then(|name| self.handler_funs.get(name).cloned())
            }
            ExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                // Either branch may be installed: keep both declarations, the
                // second as an alternative the `with` checks too. Without
                // both, nothing is known statically.
                let mut first = self.extract_handler_info(then_branch)?;
                let mut second = self.extract_handler_info(else_branch)?;
                let rest = std::mem::take(&mut second.alternatives);
                first.alternatives.push(second);
                first.alternatives.extend(rest);
                Some(first)
            }
            ExprKind::HandlerExpr { .. } => {
                // Handler expressions are registered under a synthetic name by infer_expr
                let synthetic = format!("__handler_expr_{}", expr.id.0);
                self.handlers.get(&synthetic).cloned()
            }
            _ => None,
        }
    }

    /// The handler references `expr` consists of, if it is a reference to a
    /// handler declaration, a handler expression, a call of a function that
    /// returns one, or an `if` choosing between such: what
    /// `extract_handler_info` keeps the declarations of. Empty otherwise.
    pub(crate) fn static_handler_sites(&self, expr: &Expr) -> Vec<NodeId> {
        fn go(checker: &Checker, expr: &Expr, out: &mut Vec<NodeId>) -> bool {
            match &expr.kind {
                ExprKind::Var { name } => {
                    let resolved = checker.resolved_value_name(expr.id, name);
                    let known = checker.handlers.contains_key(name)
                        || checker.handlers.contains_key(&resolved);
                    if known {
                        out.push(expr.id);
                    }
                    known
                }
                ExprKind::HandlerExpr { .. } => {
                    out.push(expr.id);
                    true
                }
                ExprKind::App { .. } => {
                    let mut head = expr;
                    while let ExprKind::App { func, .. } = &head.kind {
                        head = func;
                    }
                    let known = matches!(&head.kind, ExprKind::Var { name } if checker.handler_funs.contains_key(name));
                    if known {
                        out.push(expr.id);
                    }
                    known
                }
                ExprKind::If {
                    then_branch,
                    else_branch,
                    ..
                } => go(checker, then_branch, out) && go(checker, else_branch, out),
                _ => false,
            }
        }
        let mut out = Vec::new();
        if go(self, expr, &mut out) {
            out
        } else {
            Vec::new()
        }
    }

    /// Build a minimal HandlerInfo from a Handler type.
    /// Used for dynamic handle bindings where the handler arms aren't statically known.
    fn handler_info_from_type(&mut self, ty: &Type) -> Option<super::HandlerInfo> {
        let resolved = self.sub.apply(ty);
        if let Type::Con(ref name, ref args) = resolved
            && name == super::canonicalize_type_name("Handler")
        {
            let effects: Vec<String> = args
                .iter()
                .filter_map(|arg| {
                    if let Type::Con(eff_name, _) = self.sub.apply(arg) {
                        Some(self.normalize_handler_effect_name(eff_name))
                    } else {
                        None
                    }
                })
                .collect();
            if effects.is_empty() {
                return None;
            }
            // The callback rows the entries get are chosen at each `with`.
            let effect_entries = self.handler_type_entries(&resolved);
            let forall: Vec<u32> = effect_entries
                .iter()
                .filter_map(super::entry_callback_row)
                .flat_map(|row| row.tail_var_ids())
                .collect();
            Some(super::HandlerInfo {
                resume_row: None,
                resume_row_closed: false,
                uniform: true,
                alternatives: vec![],
                effects,
                effect_entries,
                return_type: None,
                needs_effects: super::handler_needs_of(args)
                    .map(|row| self.sub.apply_effect_row(row))
                    .unwrap_or_else(super::EffectRow::empty),
                forall,
                arm_spans: std::collections::HashMap::new(),
                where_constraints: std::collections::HashMap::new(),
                source_module: self.current_module.clone(),
                built: false,
            })
        } else {
            None
        }
    }

    /// Infer a block expression. A block is a lexical scope: the names its
    /// statements bind (`let` values, pattern variables, local functions, and
    /// the handler entries registered for `let`-bound handlers) end with it,
    /// in whatever position the block appears. The resolver already scopes
    /// blocks this way (`push_value_scope`/`pop_value_scope`); the environment
    /// here is keyed by name, so it has to be put back explicitly or an inner
    /// binding shadows (or stands in for) an outer one after the block.
    ///
    /// The block's type stays valid after the restore: it lives in the
    /// substitution, not the environment, and dropping the block's bindings
    /// only removes them from the set of types that hold a variable
    /// monomorphic, which is right once nothing can name them.
    pub(crate) fn infer_block(&mut self, stmts: &[Annotated<Stmt>]) -> Result<Type, Diagnostic> {
        let saved_env = self.env.clone();
        let mut shadowed_handlers = Vec::new();
        let result = self.infer_block_stmts(stmts, &mut shadowed_handlers);
        self.env = saved_env;
        self.restore_shadowed_handlers(shadowed_handlers);
        result
    }

    /// Infer `expr` and, if it is a block, leave that block's scope open.
    /// Two constructs are checked in the scope of a block that precedes them:
    /// a handler arm's `finally` block (`let handle = ...; resume handle` then
    /// `finally { close handle }`) and the handler clause of a `with` around a
    /// block. The caller restores the environment once that construct has
    /// been checked and hands `shadowed_handlers` to
    /// `restore_shadowed_handlers`.
    pub(crate) fn infer_expr_keeping_block_scope(
        &mut self,
        expr: &Expr,
        shadowed_handlers: &mut ShadowedHandlers,
    ) -> Result<Type, Diagnostic> {
        match &expr.kind {
            ExprKind::Block { stmts, .. } => {
                let ty = self.infer_block_stmts(stmts, shadowed_handlers)?;
                self.record_expr_type(expr.id, &ty);
                Ok(ty)
            }
            // `{ ... } with {a, b}` is one `with` layer per handler; each
            // layer's clause is in the scope of the innermost block.
            ExprKind::With {
                expr: inner,
                handler,
                ..
            } => {
                let ty =
                    self.infer_with_open(inner, handler, expr.span, expr.id, shadowed_handlers)?;
                self.record_expr_type(expr.id, &ty);
                Ok(ty)
            }
            _ => self.infer_expr(expr),
        }
    }

    /// Put back the handler entries a block's `let`s replaced. Only the names
    /// the block bound: handler expressions register themselves under
    /// synthetic per-node names that are not scoped to the block.
    pub(crate) fn restore_shadowed_handlers(&mut self, shadowed: ShadowedHandlers) {
        for (name, previous) in shadowed.into_iter().rev() {
            match previous {
                Some(info) => self.handlers.insert(name, info),
                None => self.handlers.remove(&name),
            };
        }
    }

    /// Check `ty`, inferred for `value`, against a written annotation
    /// (`let x : T = value`, `(value : T)`), and return the annotation's
    /// type. A type variable the annotation introduces stands for any type,
    /// as in a signature (`check_signature_vars_abstract`); one already in
    /// scope from the enclosing signature is that signature's variable.
    fn coerce_to_annotation(
        &mut self,
        ty: &Type,
        annotation: &crate::ast::TypeExpr,
        span: crate::token::Span,
        value: &Expr,
    ) -> Result<Type, Diagnostic> {
        let mut written = Vec::new();
        let ann_ty = self.convert_user_type_expr(annotation, &mut written);
        self.coerce_at(ty, &ann_ty, span, Some(value))?;
        let introduced: Vec<(String, u32)> = written
            .into_iter()
            .filter(|(name, id)| self.outer_named_type_vars.get(name) != Some(id))
            .collect();
        if !introduced.is_empty() {
            let outside = self.env.free_vars(&self.sub);
            self.check_signature_vars_abstract(
                &introduced,
                Some(&outside),
                &super::unify::SignatureSite {
                    what: "this annotation".to_string(),
                    body: "the annotated value".to_string(),
                    chooser: "Each use of the value".to_string(),
                },
                span,
            )?;
        }
        Ok(ann_ty)
    }

    fn infer_block_stmts(
        &mut self,
        stmts: &[Annotated<Stmt>],
        shadowed_handlers: &mut ShadowedHandlers,
    ) -> Result<Type, Diagnostic> {
        let mut last_ty = Type::unit();
        let mut errors: Vec<Diagnostic> = Vec::new();
        let mut i = 0;
        while i < stmts.len() {
            match &stmts[i].node {
                Stmt::Let {
                    pattern,
                    annotation,
                    value,
                    assert,
                    span,
                } => {
                    let sites = self.static_handler_sites(value);
                    let saved_alias_sites = std::mem::replace(&mut self.handler_alias_sites, sites);
                    let inferred = self.infer_expr(value);
                    self.handler_alias_sites = saved_alias_sites;
                    let ty = match inferred {
                        Ok(ty) => {
                            if let Some(ann) = annotation {
                                if let Err(e) = self.coerce_to_annotation(&ty, ann, *span, value) {
                                    errors.push(e);
                                    Type::Error
                                } else {
                                    ty
                                }
                            } else {
                                ty
                            }
                        }
                        Err(e) => {
                            errors.push(e);
                            Type::Error
                        }
                    };
                    let resolved_ty = self.sub.apply(&ty);
                    let has_deferred_effects = !super::effects_from_type(&resolved_ty).is_empty();
                    if let Pat::Var {
                        id: pat_id,
                        name,
                        span: var_span,
                        ..
                    } = pattern
                    {
                        self.generalize_let_binding(
                            name,
                            *pat_id,
                            *var_span,
                            &ty,
                            has_deferred_effects,
                        );
                        // If the RHS is a handler, register it so `with name` works.
                        // Also record under the pattern's NodeId in a persistent
                        // map so the lowerer can recover the info after the
                        // per-clause `handlers` save/restore wipes the entry.
                        if let Some(mut info) = self.extract_handler_info(value) {
                            // The handler's declaration carries its own type
                            // variables; what this binding handles is what
                            // its type says.
                            if let Some(typed) = self.handler_info_from_type(&ty) {
                                info.effect_entries = typed.effect_entries;
                            }
                            let previous = self.handlers.insert(name.clone(), info.clone());
                            shadowed_handlers.push((name.clone(), previous));
                            self.let_binding_handlers.insert(*pat_id, info);
                        } else if let Some(info) = self.handler_info_from_type(&ty) {
                            let previous = self.handlers.insert(name.clone(), info.clone());
                            shadowed_handlers.push((name.clone(), previous));
                            self.let_binding_handlers.insert(*pat_id, info);
                        }
                    } else {
                        if let Err(e) = self.bind_pattern(pattern, &ty) {
                            errors.push(e);
                        }
                        // `let assert` is the refutable form: it crashes when
                        // the pattern doesn't match.
                        if !*assert && let Err(e) = self.check_let_pattern_irrefutable(pattern, &ty)
                        {
                            errors.push(e);
                        }
                    }
                    last_ty = Type::unit();
                    i += 1;
                }
                Stmt::LetFun {
                    id,
                    name,
                    name_span,
                    span: fun_span,
                    ..
                } => {
                    // Group consecutive LetFun clauses with the same name
                    let fun_name = name.clone();
                    let fun_id = *id;
                    let fun_name_span = *name_span;
                    let fun_span = *fun_span;
                    let mut clauses: Vec<LocalFunClause> = Vec::new();
                    while i < stmts.len() {
                        if let Stmt::LetFun {
                            name: n,
                            params,
                            guard,
                            body,
                            ..
                        } = &stmts[i].node
                        {
                            if *n != fun_name {
                                break;
                            }
                            clauses.push((params, guard, body));
                            i += 1;
                        } else {
                            break;
                        }
                    }

                    self.infer_local_fun(&fun_name, fun_id, fun_name_span, fun_span, &clauses)?;
                    last_ty = Type::unit();
                    // Don't increment i -- the while loop already advanced it
                    continue;
                }

                Stmt::Expr(expr) => {
                    match self.infer_expr(expr) {
                        Ok(ty) => {
                            if i + 1 < stmts.len() {
                                self.pending_warnings
                                    .push(super::PendingWarning::DiscardedValue {
                                        span: expr.span,
                                        ty: ty.clone(),
                                    });
                            }
                            last_ty = ty;
                        }
                        Err(e) => {
                            errors.push(e);
                            last_ty = Type::Error;
                        }
                    }
                    i += 1;
                }
            }
        }
        if !errors.is_empty() {
            let first = errors.remove(0);
            self.collected_diagnostics.extend(errors);
            Err(first)
        } else {
            Ok(last_ty)
        }
    }

    /// Check a local function (`let f x = ...`): its clauses `clauses`,
    /// consecutive in the block, under the name bound monomorphically, then
    /// generalize it and bind it for the rest of the block.
    fn infer_local_fun(
        &mut self,
        fun_name: &str,
        fun_id: NodeId,
        fun_name_span: Span,
        fun_span: Span,
        clauses: &[LocalFunClause],
    ) -> Result<(), Diagnostic> {
        // The function's own name is bound monomorphically while its clauses
        // are checked (recursive calls use it at the one type), then
        // generalized once they are done.
        let outer_binding = self.env.get(fun_name).cloned();
        self.local_fun_self_refs
            .push((fun_name.to_string(), fun_id, Vec::new()));
        let checked = self.infer_local_fun_type(fun_name, fun_id, fun_name_span, fun_span, clauses);
        let self_refs = self
            .local_fun_self_refs
            .pop()
            .map(|(_, _, refs)| refs)
            .unwrap_or_default();
        let fun_ty = checked?;

        // Take the monomorphic self-binding out of the environment first:
        // while it is there, every variable of the function's type is free in
        // the environment and nothing would generalize.
        match outer_binding {
            Some(scheme) => self.env.insert(fun_name.to_string(), scheme),
            None => self.env.remove(fun_name),
        }
        let scheme = self.let_binding_scheme(fun_name, fun_id, &fun_ty);
        // A recursive call is at the function's own type variables, so it
        // passes on the function's own dictionaries, in the scheme's order.
        for node_id in self_refs {
            for (trait_name, var, extras) in &scheme.constraints {
                self.evidence.push(super::TraitEvidence {
                    node_id,
                    trait_name: trait_name.clone(),
                    resolved_type: None,
                    resolved_record_type: None,
                    type_var_name: Some(format!("v{var}")),
                    trait_type_args: extras.clone(),
                    self_type: Type::Var(*var),
                });
            }
        }
        self.record_type(fun_id, &fun_ty);
        self.env
            .insert_with_def(fun_name.to_string(), scheme, fun_id);
        Ok(())
    }

    /// Remember the order of a reference's instantiated constraints when one
    /// trait occurs more than once among them (see `call_constraint_order`).
    fn note_call_constraint_order(
        &mut self,
        node_id: NodeId,
        constraints: &[(String, Type, Vec<Type>)],
    ) {
        let repeats_a_trait = constraints
            .iter()
            .enumerate()
            .any(|(i, (t, _, _))| constraints[..i].iter().any(|(u, _, _)| u == t));
        if repeats_a_trait {
            self.call_constraint_order.insert(
                node_id,
                constraints
                    .iter()
                    .map(|(t, ty, _)| (t.clone(), ty.clone()))
                    .collect(),
            );
        }
    }

    /// The evidence, with each call's evidence for a trait it needs more than
    /// once put in the order of the callee's constraints (the order of its
    /// dictionary parameters). Evidence is matched to a constraint by the
    /// type it was resolved at; under the final substitution both are the
    /// same type. Evidence that matches no constraint (for the parts of a
    /// type, `Show a` under `Show (List a)`) keeps its place after them.
    pub(crate) fn evidence_in_call_order(&self) -> Vec<super::TraitEvidence> {
        let mut evidence = self.evidence.clone();
        for (node_id, order) in &self.call_constraint_order {
            let mut traits: Vec<&String> = Vec::new();
            for (t, _) in order {
                if !traits.contains(&t) {
                    traits.push(t);
                }
            }
            for trait_name in traits {
                let wanted: Vec<Type> = order
                    .iter()
                    .filter(|(t, _)| t == trait_name)
                    .map(|(_, ty)| self.sub.apply(ty))
                    .collect();
                if wanted.len() < 2 {
                    continue;
                }
                let slots: Vec<usize> = evidence
                    .iter()
                    .enumerate()
                    .filter(|(_, ev)| ev.node_id == *node_id && &ev.trait_name == trait_name)
                    .map(|(i, _)| i)
                    .collect();
                let mut unused: Vec<usize> = slots.clone();
                let mut ordered = Vec::new();
                for ty in &wanted {
                    let Some(pos) = unused
                        .iter()
                        .position(|&i| self.sub.apply(&evidence[i].self_type) == *ty)
                    else {
                        // Not every constraint has evidence (yet): leave
                        // this call's order as it was recorded.
                        ordered.clear();
                        break;
                    };
                    ordered.push(unused.remove(pos));
                }
                if ordered.is_empty() {
                    continue;
                }
                ordered.extend(unused);
                let reordered: Vec<super::TraitEvidence> =
                    ordered.iter().map(|&i| evidence[i].clone()).collect();
                for (slot, ev) in slots.into_iter().zip(reordered) {
                    evidence[slot] = ev;
                }
            }
        }
        evidence
    }

    /// Record `node_id`, a reference to `name`, if it is a recursive call of
    /// a local function whose clauses are being checked: the name is bound
    /// to that function (not shadowed by a parameter or a local `let`).
    fn note_local_fun_self_ref(&mut self, name: &str, node_id: NodeId) {
        let Some(def_id) = self.env.def_id(name) else {
            return;
        };
        if let Some((_, _, refs)) = self
            .local_fun_self_refs
            .iter_mut()
            .rev()
            .find(|(n, id, _)| n == name && *id == def_id)
        {
            refs.push(node_id);
        }
    }

    /// The type of a local function, from its clauses, with its effect row
    /// closed. Its name stays bound to that type, unquantified.
    fn infer_local_fun_type(
        &mut self,
        fun_name: &str,
        fun_id: NodeId,
        fun_name_span: Span,
        fun_span: Span,
        clauses: &[LocalFunClause],
    ) -> Result<Type, Diagnostic> {
        let fun_name = fun_name.to_string();
        let fun_ty = self.fresh_var();
        self.env.insert_with_def(
            fun_name.clone(),
            Scheme {
                forall: vec![],
                constraints: vec![],
                ty: fun_ty.clone(),
            },
            fun_id,
        );
        self.lsp.node_spans.insert(fun_id, fun_name_span);
        self.lsp.type_at_span.insert(fun_name_span, fun_ty.clone());
        self.lsp
            .definitions
            .push((fun_id, fun_name.clone(), fun_name_span));
        let arity = clauses[0].0.len();
        // Every clause shares one row variable on the innermost
        // arrow; it is bound once, after the loop, to the effects
        // of all clauses together (as `check_fun_clauses` does for
        // top-level functions). Pinning the row per clause would
        // type the function by its first clause alone.
        let clause_row = EffectRow {
            effects: vec![],
            tails: vec![self.fresh_var()],
        };
        let mut all_body_effs = EffectRow::empty();

        for (params, guard, body) in clauses {
            if params.len() != arity {
                return Err(Diagnostic::error_at(
                    fun_span,
                    format!(
                        "clause for '{}' has {} parameters, expected {}",
                        fun_name,
                        params.len(),
                        arity
                    ),
                ));
            }
            let saved_env = self.env.clone();
            let mut param_types = Vec::new();
            for pat in *params {
                let ty = self.fresh_var();
                self.bind_pattern(pat, &ty)?;
                param_types.push(ty);
            }
            if let Some(g) = guard {
                self.check_guard(g)?;
            }
            // Isolate body effects for local fun
            let saved_effs = self.save_effects();
            let body_ty = self.infer_expr(body)?;
            let body_effs = self.restore_effects(saved_effs);
            all_body_effs = self.merge_rows(&all_body_effs, &body_effs, body.span)?;
            // Build curried arrow with effects on innermost
            let mut clause_ty = body_ty;
            for (j, param_ty) in param_types.into_iter().rev().enumerate() {
                if j == 0 {
                    clause_ty =
                        Type::Fun(Box::new(param_ty), Box::new(clause_ty), clause_row.clone());
                } else {
                    clause_ty = Type::arrow(param_ty, clause_ty);
                }
            }
            self.unify_at(&fun_ty, &clause_ty, fun_span)?;
            self.env = saved_env;
        }

        // Close the shared row over what the clauses perform.
        // A recursive call performs the function's own row
        // variable, which adds nothing.
        let mut performed = self.normalize_row_at(&all_body_effs, fun_span)?;
        let own = self.spine_row_tails(&fun_ty);
        performed
            .tails
            .retain(|t| !matches!(t, Type::Var(id) if own.contains(id)));
        let closed_ty = with_row_on_arrow(self.sub.apply(&fun_ty), arity, performed);
        self.unify_at(&fun_ty, &closed_ty, fun_span)?;
        Ok(fun_ty)
    }

    /// Type-variable IDs held rigid by an enclosing `where`-bound (resolved
    /// through the substitution). A `let` binding must not generalize over a
    /// variable the surrounding function/handler holds fixed, so these are
    /// excluded from let-generalization.
    pub(crate) fn rigid_where_bound_vars(&self) -> std::collections::HashSet<u32> {
        let mut determined = std::collections::HashSet::new();
        for &bound_id in self.trait_state.where_bounds.keys() {
            if let Type::Var(resolved) = self.sub.apply(&Type::Var(bound_id)) {
                determined.insert(resolved);
            }
        }
        determined
    }

    /// Do not generalise a row variable that must stay consistent with an
    /// effect its type does not show (see `unexpressed_row_companion`): each
    /// instance would get a fresh variable free of that obligation.
    fn keep_constrained_row_vars_monomorphic(&mut self, scheme: &mut Scheme) {
        let ty = scheme.ty.clone();
        for var in scheme.forall.clone() {
            if self.unexpressed_row_companion(&ty, var).is_some() {
                scheme.forall.retain(|id| *id != var);
            }
        }
    }

    fn generalize_let_binding(
        &mut self,
        name: &str,
        pat_id: NodeId,
        var_span: Span,
        ty: &Type,
        has_deferred_effects: bool,
    ) {
        let scheme = self.let_binding_scheme(name, pat_id, ty);
        let resolved_ty = self.sub.apply(ty);
        let effects: HashSet<String> = super::effects_from_type(&resolved_ty);
        self.env.insert_with_def(name.to_string(), scheme, pat_id);
        if has_deferred_effects && !effects.is_empty() {
            let mut sorted: Vec<String> = effects.into_iter().collect();
            sorted.sort();
            self.effect_meta
                .known_let_bindings
                .insert(name.to_string(), sorted);
        }
        self.lsp.node_spans.insert(pat_id, var_span);
        self.record_type_at_span(var_span, ty);
        self.lsp
            .definitions
            .push((pat_id, name.to_string(), var_span));
    }

    /// Generalize the type of a local binding (`let x = value` or a local
    /// function `let f x = ...`) once its definition has been checked and
    /// its own name is no longer in the environment. Trait constraints on
    /// generalized variables move into the scheme; when they need
    /// dictionaries, the binding is recorded in `let_dict_params` so the
    /// elaborator gives it dictionary parameters.
    fn let_binding_scheme(&mut self, name: &str, pat_id: NodeId, ty: &Type) -> Scheme {
        // An open-row trait method bound here without its impl being known
        // (`let f = decode`) keeps its effects as `..a` on the generalised
        // type, so each use of the binding is checked again.
        if !self.trait_state.open_row_refs.is_empty() {
            let about_to_generalize = self.generalize(ty).forall;
            self.resolve_open_row_refs(super::open_row_refs::OpenRowFinish::Generalized(
                &about_to_generalize,
            ));
        }
        let mut scheme = self.generalize(ty);

        // A variable held rigid by an enclosing `where`-bound must not be
        // generalized: the surrounding function/handler holds it fixed, so
        // generalizing would hand each use of this binding a fresh variable.
        let rigid_vars = self.rigid_where_bound_vars();
        if !rigid_vars.is_empty() {
            scheme.forall.retain(|id| !rigid_vars.contains(id));
        }
        self.keep_constrained_row_vars_monomorphic(&mut scheme);

        self.trait_state.pending_constraints.retain(
            |(trait_name, _trait_type_args, cty, _span, node_id)| {
                let resolved = self.sub.apply(cty);
                if let Type::Var(id) = resolved
                    && scheme.forall.contains(&id)
                {
                    if !scheme
                        .constraints
                        .iter()
                        .any(|(t, v, _)| t == trait_name && *v == id)
                    {
                        // Resolve extra type arg var IDs through substitution
                        let extra_resolved: Vec<Type> =
                            _trait_type_args.iter().map(|t| self.sub.apply(t)).collect();
                        scheme
                            .constraints
                            .push((trait_name.clone(), id, extra_resolved));
                    }
                    // Name the variable, so the use takes the dictionary
                    // for it: with two variables needing the same trait
                    // (`show a <> show b`), the trait alone is ambiguous.
                    self.evidence.push(super::TraitEvidence {
                        node_id: *node_id,
                        trait_name: trait_name.clone(),
                        resolved_type: None,
                        resolved_record_type: None,
                        type_var_name: Some(format!("v{id}")),
                        trait_type_args: _trait_type_args.clone(),
                        self_type: Type::Var(id),
                    });
                    return false;
                }
                true
            },
        );

        let operator_traits: std::collections::HashSet<&str> = ["Num", "Eq"].into_iter().collect();
        let dict_params: Vec<(String, String)> = scheme
            .constraints
            .iter()
            .filter(|(t, _, _)| !operator_traits.contains(t.as_str()))
            .map(|(t, id, _)| (t.clone(), format!("v{}", id)))
            .collect();
        if !dict_params.is_empty() {
            let resolved_ty = self.sub.apply(ty);
            let mut arity = 0usize;
            let mut t = &resolved_ty;
            while let Type::Fun(_, ret, _) = t {
                arity += 1;
                t = ret;
            }
            self.let_dict_params.insert(
                (name.to_string(), pat_id),
                crate::typechecker::result::LetDictInfo {
                    params: dict_params,
                    value_arity: arity,
                },
            );
        }
        scheme
    }
}

/// One clause of a local function: its parameters, guard and body.
type LocalFunClause<'a> = (&'a [Pat], &'a Option<Box<Expr>>, &'a Expr);
