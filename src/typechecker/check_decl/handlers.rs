use super::*;

/// How the row variable for what a named handler's `resume` runs beyond
/// its `needs` (`ρ_R`) is shown, where a declared row variable's name would be.
const RESUME_ROW_NAME: &str = "the handled computation's effects";

impl Checker {
    pub(crate) fn register_new_effect(
        &mut self,
        name: &str,
        source: &ast::EffectRef,
    ) -> Result<(), Diagnostic> {
        let source_name = self.resolved_effect_name(source.id, &source.name);
        let source_info = self.effects.get(&source_name).cloned().ok_or_else(|| {
            Diagnostic::error_at(source.span, format!("undefined effect: {}", source.name))
        })?;
        let mut args = self.convert_effect_ref_args(source, &mut vec![]);
        // The callback row stays the new effect's own.
        if source_info.callback_row.is_some() {
            args.pop();
        }
        // A `neweffect` is one fixed instance. With a type variable in its
        // source every operation call would pick its own type for it, and
        // nothing would tie those to the type its handler was written for.
        let mut free = Vec::new();
        for arg in &args {
            crate::typechecker::collect_free_vars(arg, &mut free);
        }
        if !free.is_empty() || source.type_args.len() != source_info.type_params.len() {
            return Err(Diagnostic::error_at(
                source.span,
                format!(
                    "neweffect `{}` must fix every type argument of `{}` to a concrete type (for \
                     example `neweffect {} = {} Int`): a `neweffect` names a single instance of \
                     the effect, so it cannot be generic",
                    name, source.name, name, source.name
                ),
            ));
        }
        if args.len() != source_info.type_params.len() {
            return Err(Diagnostic::error_at(
                source.span,
                format!(
                    "neweffect source `{}` expects {} type argument(s), got {}",
                    source.name,
                    source_info.type_params.len(),
                    args.len()
                ),
            ));
        }
        let mapping: std::collections::HashMap<u32, Type> =
            source_info.type_params.iter().copied().zip(args).collect();
        let canonical = self
            .current_module
            .as_ref()
            .map(|module| format!("{}.{}", module, name))
            .unwrap_or_else(|| name.to_string());
        let ops = source_info
            .ops
            .iter()
            .map(|op| EffectOpSig {
                name: op.name.clone(),
                effect_name: canonical.clone(),
                params: op
                    .params
                    .iter()
                    .map(|(label, ty)| (label.clone(), Self::replace_vars(ty, &mapping)))
                    .collect(),
                return_type: Self::replace_vars(&op.return_type, &mapping),
                needs: self.replace_vars_in_effect_row(&op.needs, &mapping),
                constraints: op
                    .constraints
                    .iter()
                    .map(|(tr, id, extra)| {
                        let mapped_id = mapping
                            .get(id)
                            .and_then(|ty| match ty {
                                Type::Var(id) => Some(*id),
                                _ => None,
                            })
                            .unwrap_or(*id);
                        (
                            tr.clone(),
                            mapped_id,
                            extra
                                .iter()
                                .map(|ty| Self::replace_vars(ty, &mapping))
                                .collect(),
                        )
                    })
                    .collect(),
            })
            .collect();
        self.effects.insert(
            canonical.clone(),
            EffectDefInfo {
                type_params: vec![],
                callback_row: source_info.callback_row,
                ops,
                op_spans: source_info.op_spans,
                source_module: self.current_module.clone(),
            },
        );
        self.type_arity.insert(canonical, 0);
        self.type_arity.insert(name.to_string(), 0);
        Ok(())
    }

    /// Phase 1: Register effect name and type params (stub with empty ops).
    /// Called first for ALL effects so that forward references between effects
    /// (e.g. Process referencing Actor) resolve during op signature processing.
    pub(crate) fn register_effect_stub(
        &mut self,
        name: &str,
        effect_type_params: &[TypeParam],
        has_callback_row: bool,
    ) {
        let mut type_param_ids = Vec::new();
        for _ in effect_type_params {
            let var = self.fresh_var();
            let id = match &var {
                Type::Var(id) => *id,
                _ => unreachable!(),
            };
            type_param_ids.push(id);
        }
        let callback_row = has_callback_row.then(|| {
            let id = self.next_var;
            self.next_var += 1;
            id
        });
        let key = if let Some(module) = &self.current_module {
            format!("{}.{}", module, name)
        } else {
            name.into()
        };
        self.effects.insert(
            key,
            EffectDefInfo {
                type_params: type_param_ids,
                callback_row,
                ops: vec![],
                op_spans: std::collections::HashMap::new(),
                source_module: self.current_module.clone(),
            },
        );
        self.type_arity
            .insert(name.into(), effect_type_params.len());
        if let Some(module) = &self.current_module {
            self.type_arity
                .insert(format!("{}.{}", module, name), effect_type_params.len());
        }
    }

    /// Phase 2: Fill in effect op signatures (after all effect stubs are registered).
    pub(crate) fn register_effect_ops(
        &mut self,
        name: &str,
        effect_type_params: &[TypeParam],
        callback_row: Option<&(String, Span)>,
        operations: &[&ast::EffectOp],
    ) -> Result<(), Diagnostic> {
        let key = if let Some(module) = &self.current_module {
            format!("{}.{}", module, name)
        } else {
            name.to_string()
        };
        // Retrieve the type param IDs created during stub registration.
        let type_param_ids = self
            .effects
            .get(&key)
            .map(|info| info.type_params.clone())
            .unwrap_or_default();
        let callback_row_id = self.effects.get(&key).and_then(|info| info.callback_row);

        let mut shared_params: Vec<(String, u32)> = effect_type_params
            .iter()
            .zip(type_param_ids.iter())
            .map(|(tp, &id)| (tp.name.clone(), id))
            .collect();
        if let (Some((row_name, _)), Some(id)) = (callback_row, callback_row_id) {
            shared_params.push((row_name.clone(), id));
        }

        let mut ops = Vec::new();
        let mut op_spans = std::collections::HashMap::new();
        for op in operations {
            let mut params_list = shared_params.clone();
            let param_types: Vec<(String, Type)> = op
                .params
                .iter()
                .map(|(label, texpr)| {
                    (
                        label.clone(),
                        self.convert_user_type_expr(texpr, &mut params_list),
                    )
                })
                .collect();
            let return_type = self.convert_user_type_expr(&op.return_type, &mut params_list);
            // Convert the op's own `needs` clause to an EffectRow
            let needs = if !op.effects.is_empty() || !op.effect_row_var.is_empty() {
                let mut effect_refs: Vec<EffectEntry> = Vec::new();
                for e in &op.effects {
                    let args = self.convert_effect_ref_args(e, &mut params_list);
                    let resolved_name = self.resolved_effect_name(e.id, &e.name);
                    self.push_declared_effect(
                        &mut effect_refs,
                        EffectEntry::unnamed(resolved_name, args),
                        e.span,
                    )?;
                }
                let tails: Vec<Type> = op
                    .effect_row_var
                    .iter()
                    .map(|(rv_name, _)| {
                        let id =
                            if let Some((_, id)) = params_list.iter().find(|(n, _)| n == rv_name) {
                                *id
                            } else {
                                let id = self.next_var;
                                self.next_var += 1;
                                params_list.push((rv_name.clone(), id));
                                id
                            };
                        Type::Var(id)
                    })
                    .collect();
                EffectRow {
                    effects: effect_refs,
                    tails,
                }
            } else {
                EffectRow::empty()
            };
            let mut constraints = Vec::new();
            for bound in &op.where_clause {
                for tr in &bound.traits {
                    let resolved = self.resolved_trait_name_at(tr.id, &tr.name);
                    self.lsp.type_references.push((tr.span, resolved));
                }
                let Some(var_id) = params_list
                    .iter()
                    .find(|(n, _)| *n == bound.type_var)
                    .map(|(_, id)| *id)
                else {
                    return Err(Diagnostic::error_at(
                        op.span,
                        format!(
                            "where clause references unknown type variable '{}' in effect operation '{}'",
                            bound.type_var, op.name
                        ),
                    ));
                };
                // Remember the source name of this op type variable so handler
                // arm bodies (and elaboration) can name the dictionary param
                // consistently (`__dict_<Trait>_<var>`). The var id is globally
                // unique to this op, so this never collides with other bindings.
                self.trait_state
                    .where_bound_var_names
                    .insert(var_id, bound.type_var.clone());
                for tr in &bound.traits {
                    let resolved_trait = self.resolved_trait_name_at(tr.id, &tr.name);
                    let extra_types: Vec<Type> = tr
                        .type_args
                        .iter()
                        .map(|te| self.convert_user_type_expr(te, &mut params_list))
                        .collect();
                    constraints.push((resolved_trait, var_id, extra_types));
                }
            }
            self.check_op_rows(
                name,
                &op.name,
                op.span,
                callback_row.map(|(row, _)| row.as_str()),
                callback_row_id,
                &param_types,
                &return_type,
                &needs,
            )?;
            op_spans.insert(op.name.clone(), op.span);
            ops.push(EffectOpSig {
                name: op.name.clone(),
                effect_name: name.to_string(),
                params: param_types,
                return_type,
                needs,
                constraints,
            });
        }
        self.scope_map
            .register_effect_ops(&key, ops.iter().map(|op| op.name.as_str()));
        if let Some(info) = self.effects.get_mut(&key) {
            info.ops = ops;
            info.op_spans = op_spans;
        }
        Ok(())
    }

    /// An operation's row variables. A callback passed to an operation runs
    /// where the operation is handled, so an open row in a callback's type
    /// must be the effect's declared callback row (`effect Twice {..r}`),
    /// which the handler's `with` passes on to its surroundings; it is not
    /// performed where the operation is called, so it does not belong in the
    /// operation's own `needs`.
    #[allow(clippy::too_many_arguments)]
    fn check_op_rows(
        &self,
        effect: &str,
        op: &str,
        span: Span,
        callback_row: Option<&str>,
        callback_row_id: Option<u32>,
        params: &[(String, Type)],
        return_type: &Type,
        needs: &EffectRow,
    ) -> Result<(), Diagnostic> {
        let declared_row = callback_row.unwrap_or("r");
        if let Some(id) = callback_row_id
            && needs.tail_var_ids().contains(&id)
        {
            return Err(Diagnostic::error_at(
                span,
                format!(
                    "operation `{op}` lists the callback row `..{declared_row}` in its `needs`. A \
                     callback runs where `{op}` is handled, so the handler's `with` performs \
                     what it does, not the call to `{op}`: remove `..{declared_row}` from the \
                     `needs` of `{op}`"
                ),
            ));
        }
        let mut tails = Vec::new();
        for (_, ty) in params {
            crate::typechecker::infer::collect_row_tail_vars(ty, &mut tails);
        }
        crate::typechecker::infer::collect_row_tail_vars(return_type, &mut tails);
        tails.extend(needs.tail_var_ids());
        if tails.iter().any(|tail| Some(*tail) != callback_row_id) {
            let fix = match callback_row {
                Some(row) => format!(
                    "use the effect's callback row `..{row}` for what its callbacks perform"
                ),
                None => format!(
                    "declare the row on the effect (`effect {effect} {{..r}} {{ ... }}`), use \
                     `..r` for what the callbacks perform, and leave it out of the operation's \
                     `needs`"
                ),
            };
            return Err(Diagnostic::error_at(
                span,
                format!(
                    "operation `{op}` has an open effect row of its own. A callback passed to an \
                     operation runs where the operation is handled, and the handler's `with` \
                     performs what it does: {fix}"
                ),
            ));
        }
        Ok(())
    }

    /// Register an effect operation's own `where` constraints as where-bound
    /// assumptions, so a handler arm body implementing that operation may use
    /// the trait on the operation's abstract type variable.
    pub(crate) fn add_op_constraint_where_bounds(
        &mut self,
        constraints: &[(String, u32, Vec<Type>)],
    ) {
        for (trait_name, var_id, extra_types) in constraints {
            self.trait_state
                .where_bounds
                .entry(*var_id)
                .or_default()
                .insert(trait_name.clone());
            if !extra_types.is_empty() {
                self.trait_state
                    .where_bound_trait_args
                    .insert((*var_id, trait_name.clone()), extra_types.clone());
            }
        }
    }

    pub(crate) fn register_handler(&mut self, decl: &ast::Decl) -> Result<(), Diagnostic> {
        let ast::Decl::HandlerDef {
            id: def_id,
            name,
            name_span,
            body,
            span,
            ..
        } = decl
        else {
            unreachable!("register_handler called with non-HandlerDef");
        };
        let ast::HandlerBody {
            effects: effect_names,
            needs,
            where_clause,
            arms,
            return_clause,
        } = body;
        let return_clause = return_clause.as_deref();
        // Save and clear effect/field tracking for this handler body
        let body_scope = self.enter_scope();

        // Build type param bindings from handler's effect refs.
        // E.g. `handler counter for State Int` with effect State s:
        //   creates mapping {s_var_id -> Int}
        // Also track type variable names -> var IDs for where clause binding.
        let mut handler_type_mapping: std::collections::HashMap<u32, Type> =
            std::collections::HashMap::new();
        let mut type_var_params: Vec<(String, u32)> = Vec::new();
        for effect_ref in effect_names {
            self.record_effect_ref(effect_ref);
            let resolved_effect_name = self.resolved_effect_name(effect_ref.id, &effect_ref.name);
            if let Some(info) = self.effects.get(&resolved_effect_name) {
                let info = info.clone();
                for (i, &param_id) in info.type_params.iter().enumerate() {
                    if let Some(type_arg_expr) = effect_ref.type_args.get(i) {
                        let concrete_ty =
                            self.convert_type_expr_inner(type_arg_expr, &mut type_var_params);
                        let concrete_ty = self.canonicalize_handler_effect_types(concrete_ty);
                        handler_type_mapping.insert(param_id, concrete_ty);
                    }
                }
            } else {
                self.collected_diagnostics.push(Diagnostic::error_at(
                    effect_ref.span,
                    format!("undefined effect: {}", effect_ref.name),
                ));
            }
        }

        // Register where clause bounds on handler type params.
        // E.g. `handler show_store for Store a where {a: Show}` registers Show bound on `a`'s var.
        for bound in where_clause {
            if let Some((_, var_id)) = type_var_params.iter().find(|(n, _)| n == &bound.type_var) {
                self.trait_state
                    .where_bound_var_names
                    .insert(*var_id, bound.type_var.clone());
                for tr in &bound.traits {
                    let resolved_req = self.resolved_trait_name_at(tr.id, &tr.name);
                    self.lsp
                        .type_references
                        .push((tr.span, resolved_req.clone()));
                    self.trait_state
                        .where_bounds
                        .entry(*var_id)
                        .or_default()
                        .insert(resolved_req);
                }
            } else {
                self.collected_diagnostics.push(Diagnostic::error_at(
                    *span,
                    format!(
                        "where clause references unknown type variable '{}' in {}",
                        bound.type_var,
                        handler_label(name)
                    ),
                ));
            }
        }

        let saved_outer_named = self.outer_named_type_vars.clone();
        for (name, var_id) in &type_var_params {
            self.outer_named_type_vars.insert(name.clone(), *var_id);
        }

        // Fresh type variable for the handler's answer type. The return
        // clause (if any) constrains it first, then the arms.
        let answer_ty = self.fresh_var();

        // Save effects and start fresh for handler body checking
        let handler_saved_effs = self.save_effects();

        // Build effect row from handler's `needs` clause so `finally` blocks can
        // use these effects (they're already provided by the handler's caller).
        let needs_row = self.effect_row_from_refs(needs);

        // Check the return clause body if present, capturing the param var.
        // Its types are frozen once the arms have been checked too.
        let return_param = if let Some(rc) = return_clause {
            let saved_env = self.env.clone();
            let saved_resume = self.resume_type.take();
            let param_ty = self.fresh_var();
            let param_var_id = match &param_ty {
                Type::Var(id) => *id,
                _ => unreachable!(),
            };
            if let Some(pat) = rc.params.first() {
                self.bind_pattern(pat, &param_ty)?;
            }
            let ret_ty = self.infer_expr(&rc.body)?;
            // Constrain answer_ty to match the return clause's body type
            if let Err(e) =
                self.coerce_expected_first_at(&answer_ty, &ret_ty, rc.body.span, Some(&rc.body))
            {
                self.collected_diagnostics.push(e);
            }
            self.resume_type = saved_resume;
            self.env = saved_env;
            Some(param_var_id)
        } else {
            None
        };

        // What `resume` returns and performs in the arms. The handler is
        // installed around computations it does not know, so what resuming
        // runs (the rest of the handled computation beyond the handled
        // effects) is a row variable `ρ_R` the arms must treat as chosen by
        // each `with` (rigid), next to the handler's `needs`. It is bound to
        // what the computation leaves unhandled at each `with`. The answer
        // type gets room on its arrows for functions that resume, as for an
        // inline `with`, closed again once the arms are checked.
        let vars_before = self.next_var;
        let resume_rest = self.fresh_var();
        let Type::Var(resume_rest_id) = resume_rest else {
            unreachable!("fresh_var is a variable")
        };
        self.rigid_row_vars.insert(
            resume_rest_id,
            crate::typechecker::RigidRowVar {
                name: RESUME_ROW_NAME.to_string(),
                companions: needs_row.effects.clone(),
            },
        );
        let resume_row = EffectRow {
            effects: needs_row.effects.clone(),
            tails: vec![resume_rest.clone()],
        };
        let answer_ty = self.open_answer_spine(&answer_ty, *def_id);
        self.resume_rows.insert(*def_id, resume_row.clone());

        // Validate that each arm's operation belongs to the handler's declared effects
        let mut seen_ops: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut arm_spans: std::collections::HashMap<String, Span> =
            std::collections::HashMap::new();
        for arm_ann in arms {
            let arm = &arm_ann.node;
            if !seen_ops.insert(arm.op_name.clone()) {
                return Err(Diagnostic::error_at(
                    arm.span,
                    format!("duplicate handler arm for operation '{}'", arm.op_name),
                ));
            }
            let mut belongs_to_declared = false;
            let mut matched_op: Option<EffectOpSig> = None;
            for effect_ref in effect_names {
                let resolved_effect_name =
                    self.resolved_effect_name(effect_ref.id, &effect_ref.name);
                if let Some(info) = self.effects.get(&resolved_effect_name)
                    && let Some(op) = info.ops.iter().find(|o| o.name == arm.op_name)
                {
                    if belongs_to_declared {
                        return Err(Diagnostic::error_at(
                            arm.span,
                            format!(
                                "ambiguous handler arm '{}': operation exists in multiple effects",
                                arm.op_name
                            ),
                        ));
                    }
                    belongs_to_declared = true;
                    self.lsp.effect_at_node.insert(
                        arm.id,
                        EffectEntry {
                            name: resolved_effect_name.clone(),
                            args: info
                                .type_params
                                .iter()
                                .map(|param| {
                                    handler_type_mapping
                                        .get(param)
                                        .cloned()
                                        .unwrap_or(Type::Var(*param))
                                })
                                .collect(),
                        },
                    );
                    // Record arm span -> (op definition span, source module) for LSP go-to-def (level 2)
                    if let Some(&op_span) = info.op_spans.get(&arm.op_name) {
                        self.lsp
                            .handler_arm_targets
                            .insert(arm.span, (op_span, info.source_module.clone()));
                    }
                    arm_spans.insert(arm.op_name.clone(), arm.span);
                    // Apply handler type bindings to specialize the op signature
                    let specialized = EffectOpSig {
                        name: op.name.clone(),
                        effect_name: op.effect_name.clone(),
                        params: op
                            .params
                            .iter()
                            .map(|(label, t)| {
                                (label.clone(), Self::replace_vars(t, &handler_type_mapping))
                            })
                            .collect(),
                        return_type: Self::replace_vars(&op.return_type, &handler_type_mapping),
                        needs: op.needs.clone(),
                        constraints: op
                            .constraints
                            .iter()
                            .map(|(trait_name, var_id, extra_types)| {
                                let mapped_id = match handler_type_mapping.get(var_id) {
                                    Some(Type::Var(id)) => *id,
                                    _ => *var_id,
                                };
                                let mapped_extras = extra_types
                                    .iter()
                                    .map(|ty| Self::replace_vars(ty, &handler_type_mapping))
                                    .collect();
                                (trait_name.clone(), mapped_id, mapped_extras)
                            })
                            .collect(),
                    };
                    matched_op = Some(specialized);
                }
            }
            if !belongs_to_declared {
                return Err(Diagnostic::error_at(
                    arm.span,
                    format!(
                        "handler arm '{}' is not an operation of {}",
                        arm.op_name,
                        effect_names
                            .iter()
                            .map(|e| format!("'{}'", e.name))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                ));
            }

            let mut op_sig = matched_op.unwrap();

            // The effect's own parameters: the handler's declaration
            // (`for Scope String`, `for Scope a`) says what they are.
            let mut arm_own_params: Vec<u32> = Vec::new();
            for effect_ref in effect_names {
                let resolved = self.resolved_effect_name(effect_ref.id, &effect_ref.name);
                if let Some(info) = self.effects.get(&resolved) {
                    arm_own_params.extend(info.type_params.iter().copied());
                }
            }
            for ty in handler_type_mapping.values() {
                crate::typechecker::unify::collect_free_vars(ty, &mut arm_own_params);
            }

            // The operation's row variables (`..r` on a callback) and type
            // variables are stored once, with the effect. Give this arm its
            // own copies: an arm may close a row variable (see
            // `check_rigid_row_vars_abstract`), and that must not reach the
            // other handlers of the effect, where the same variable would
            // then stand for this arm's effects. A handler for the same
            // operation nested in this arm would likewise find this arm's
            // type variables in its environment.
            {
                let mut row_vars = std::collections::HashMap::new();
                for (_, param_ty) in &op_sig.params {
                    Self::collect_rigid_row_vars(param_ty, &[], &mut row_vars);
                }
                Self::collect_rigid_row_vars(&op_sig.return_type, &[], &mut row_vars);
                Self::collect_rigid_row_vars_in_row(&op_sig.needs, &[], &mut row_vars);
                let mut ids: Vec<u32> = row_vars.into_keys().collect();
                for var in Self::op_sig_type_vars(&op_sig, &arm_own_params) {
                    if !ids.contains(&var) {
                        ids.push(var);
                    }
                }
                ids.sort_unstable();
                // A constrained variable (`a: Trait`, as a type or as a
                // tail `..a`) keeps its identity: dictionaries are named
                // after it.
                ids.retain(|id| !op_sig.constraints.iter().any(|(_, var, _)| var == id));
                if !ids.is_empty() {
                    let fresh: std::collections::HashMap<u32, Type> =
                        ids.into_iter().map(|id| (id, self.fresh_var())).collect();
                    op_sig.params = op_sig
                        .params
                        .iter()
                        .map(|(label, t)| (label.clone(), Self::replace_vars(t, &fresh)))
                        .collect();
                    op_sig.return_type = Self::replace_vars(&op_sig.return_type, &fresh);
                    op_sig.needs = self.replace_vars_in_effect_row(&op_sig.needs, &fresh);
                }
            }

            // The operation's signature is a declared type the arm must
            // implement as written: its row variables are chosen by whoever
            // performs the operation.
            let mut arm_rigid_rows = std::collections::HashMap::new();
            for (_, param_ty) in &op_sig.params {
                Self::collect_rigid_row_vars(param_ty, &[], &mut arm_rigid_rows);
            }
            Self::collect_rigid_row_vars(&op_sig.return_type, &[], &mut arm_rigid_rows);
            Self::collect_rigid_row_vars_in_row(&op_sig.needs, &[], &mut arm_rigid_rows);
            self.rigid_row_vars
                .extend(arm_rigid_rows.iter().map(|(id, info)| (*id, info.clone())));

            // Likewise the type variables the operation uses as effect
            // arguments (`e` in a callback's `needs {Fail e}`). The effect's
            // own parameters are not among them.
            let arm_effect_arg_vars: Vec<(u32, String)> = self
                .op_sig_effect_arg_vars(&op_sig)
                .into_iter()
                .filter(|(var, _)| !arm_own_params.contains(var))
                .collect();
            // All the type variables the performer chooses, not only those
            // used as effect arguments.
            let arm_op_type_vars = Self::op_sig_type_vars(&op_sig, &arm_own_params);

            // Bind op params and set resume context, then check body
            let saved_env = self.env.clone();
            let saved_resume = self.resume_type.take();
            let saved_resume_ret = self.resume_return_type.take();
            let saved_resume_effs = self.resume_effects.take();
            self.resume_type = Some(op_sig.return_type.clone());
            self.resume_return_type = Some(answer_ty.clone());
            self.resume_effects = Some(resume_row.clone());

            for (i, pat) in arm.params.iter().enumerate() {
                let param_ty = if i < op_sig.params.len() {
                    op_sig.params[i].1.clone()
                } else {
                    self.fresh_var()
                };
                self.bind_pattern(pat, &param_ty)?;
            }

            // The operation's own `where` constraints (e.g. `set : a -> a -> Unit
            // where {a: PgType}`) hold as *assumptions* inside the arm body: the
            // handler is implementing the op, so it may use the trait on the
            // op's abstract type var just like a function body may use its own
            // where-bounds. Register them as where-bounds so trait method calls
            // in the body discharge against them. Like the handler's own
            // `where_clause` bounds above, these persist until the global
            // `check_pending_constraints` pass (which snapshots `where_bounds`);
            // they key off the op signature's own var ids, which are globally
            // unique and never appear at call sites (those instantiate fresh).
            self.add_op_constraint_where_bounds(&op_sig.constraints);

            // A `finally` block sees what the arm body's block binds, so with
            // one present that block's scope stays open until the `finally`
            // block has been checked.
            let mut body_handlers = Vec::new();
            let body_ty = if arm.finally_block.is_some() {
                self.infer_expr_keeping_block_scope(&arm.body, &mut body_handlers)?
            } else {
                self.infer_expr(&arm.body)?
            };
            if let Err(e) =
                self.coerce_expected_first_at(&answer_ty, &body_ty, arm.span, Some(&arm.body))
            {
                self.collected_diagnostics.push(e);
            }
            // An open-row trait method the arm used as a value: settle what
            // is known (see `open_row_refs.rs`). A handler expression is
            // checked inside a function body, whose own references stay.
            self.resolve_open_row_refs(crate::typechecker::open_row_refs::OpenRowFinish::Keep);
            self.check_rigid_row_vars_abstract(
                &arm_rigid_rows,
                &format!("operation `{}`", arm.op_name),
                arm.span,
                true,
            )?;
            self.check_effect_arg_vars_abstract(
                &arm_effect_arg_vars,
                &[],
                true,
                &format!("operation `{}`", arm.op_name),
                arm.span,
            )?;
            {
                // What the arms have performed so far goes to the handler's
                // `needs`, outside the arm.
                let performed = self.effect_row.effects.clone();
                self.check_effect_arg_vars_stay_inside(
                    &arm_effect_arg_vars,
                    &performed,
                    Some(&answer_ty),
                    &format!("operation `{}`", arm.op_name),
                    arm.span,
                )?;
                self.check_op_type_vars_abstract(
                    &arm_op_type_vars,
                    || {
                        let mut types = vec![answer_ty.clone()];
                        types.extend(arm_own_params.iter().map(|var| Type::Var(*var)));
                        let resume_effects = self.sub.apply_effect_row(&resume_row);
                        self.vars_outside_arm(
                            &saved_env,
                            &types,
                            &[&performed, &resume_effects.effects],
                        )
                    },
                    &arm.op_name,
                    arm.span,
                )?;
            }

            // Typecheck optional `finally` block: may use the handler's `needs` effects
            // (they're already provided by the caller) but must not introduce new ones.
            if let Some(ref finally_expr) = arm.finally_block {
                let saved_effs = self.save_effects();
                let _finally_ty = self.infer_expr(finally_expr)?;
                let finally_effs = self.restore_effects(saved_effs);
                if let Err(e) = self.check_effects_via_row(
                    &finally_effs,
                    &needs_row,
                    None,
                    &format!("finally block for '{}'", arm.op_name),
                    finally_expr.span,
                ) {
                    self.collected_diagnostics.push(e);
                }
            }
            self.restore_shadowed_handlers(body_handlers);

            self.resume_type = saved_resume;
            self.resume_return_type = saved_resume_ret;
            self.resume_effects = saved_resume_effs;
            self.env = saved_env;
        }

        // The arms may not have relied on what the handled computation
        // performs: `ρ_R` must still be open (renamed at most), or closed to
        // `{}` (a function that resumes was put where no effects may be
        // performed). The latter is kept as a requirement on every `with`
        // installing the handler: the computation must leave nothing
        // unhandled (`resume_row_closed`). Any other binding (`ρ_R` given
        // named effects) would hold only for computations performing
        // exactly those, and stays an error.
        self.close_slack(*def_id, vars_before, *span)?;
        self.rigid_row_vars.remove(&resume_rest_id);
        let resume_rest_row = self.sub.apply_effect_row(&EffectRow {
            effects: vec![],
            tails: vec![resume_rest.clone()],
        });
        let resume_row_closed = resume_rest_row.is_empty();
        if !resume_rest_row.effects.is_empty() {
            let mut names: Vec<String> = resume_rest_row
                .effects
                .iter()
                .map(|e| self.prettify_effect_entry(e))
                .collect();
            names.sort();
            let err_span = arms.first().map(|a| a.node.span).unwrap_or(*span);
            return Err(Diagnostic::error_at(
                err_span,
                format!(
                    "handler '{name}' resumes inside a function that is used where only {{{}}} \
                     may be performed, but resuming runs the rest of the computation the \
                     handler is installed around, which can perform any effect the handler \
                     does not handle. Use the function where its effects are allowed, or \
                     write the handler inline at the `with`, where that computation is known",
                    names.join(", ")
                ),
            ));
        }
        let resume_rest_roots = resume_rest_row.tail_var_ids();

        // Freeze by applying sub: resolves internal handler vars but leaves
        // polymorphic vars (handler type params, answer type, `ρ_R`) as free
        // Var nodes. Without a return clause the handler doesn't transform
        // the result type: usage sites get the answer type as a template.
        let frozen_answer = self.sub.apply(&answer_ty);
        // A uniform handler leaves the answer type to the computation, like
        // Koka's first-class handlers (`∀ε a. (() -> ⟨E|ε⟩ a) -> ε a`): no
        // `return` clause but the identity, and arms that do not decide the
        // answer type. Only such a handler can be installed by a `with` that
        // knows it by its `Handler E` type alone.
        let identity_return = return_clause.is_none_or(|rc| {
            matches!(
                (rc.params.first(), &rc.body.kind),
                (Some(ast::Pat::Var { name: param, .. }), ast::ExprKind::Var { name: body, .. })
                    if param == body
            )
        });
        let uniform = identity_return
            && matches!(&frozen_answer, Type::Var(id) if !saved_outer_named.values().any(|v| v == id));
        let handler_return_type = match return_param {
            Some(param_var_id) => Some((self.sub.apply(&Type::Var(param_var_id)), frozen_answer)),
            None => Some((frozen_answer.clone(), frozen_answer)),
        };

        // Collect accumulated handler effects and restore outer scope
        // Resolved here so that only the handler's genuinely free type
        // variables are instantiated per use: an arm that performs
        // `Fail Int` needs `Fail Int` wherever the handler is installed.
        let all_handler_effs = self.restore_effects(handler_saved_effs);
        let mut all_handler_effs = self.normalize_row_at(&all_handler_effs, *span)?;
        // What resuming performs beyond `needs` is the handled computation's,
        // not the handler's.
        all_handler_effs
            .tails
            .retain(|t| !matches!(t, Type::Var(id) if resume_rest_roots.contains(id)));
        let _scope_result = self.exit_scope(body_scope);
        let declared_effects: std::collections::HashSet<String> = needs
            .iter()
            .map(|e| {
                self.resolve_effect(&e.name)
                    .and_then(|info| {
                        let short = e.name.rsplit('.').next().unwrap_or(&e.name);
                        info.source_module
                            .as_ref()
                            .map(|m| format!("{}.{}", m, short))
                    })
                    .unwrap_or_else(|| {
                        if let Some(m) = &self.current_module {
                            format!("{}.{}", m, e.name)
                        } else {
                            e.name.clone()
                        }
                    })
            })
            .collect();

        let body_effects: std::collections::HashSet<String> = all_handler_effs
            .effects
            .iter()
            .map(|e| e.name.clone())
            .collect();
        if !body_effects.is_empty() || !declared_effects.is_empty() {
            let err_span = arms.first().map(|a| a.node.span).unwrap_or(*span);
            let undeclared: Vec<String> = body_effects
                .difference(&declared_effects)
                .cloned()
                .collect();
            if !undeclared.is_empty() {
                let mut sorted = undeclared;
                sorted.sort();
                let label = handler_label(name);
                if declared_effects.is_empty() {
                    return Err(Diagnostic::error_at(
                        err_span,
                        format!(
                            "{} uses effects {{{}}} but has no 'needs' declaration",
                            label,
                            sorted.join(", ")
                        ),
                    ));
                } else {
                    return Err(Diagnostic::error_at(
                        err_span,
                        format!(
                            "{} uses effects {{{}}} not declared in its 'needs' clause",
                            label,
                            sorted.join(", ")
                        ),
                    ));
                }
            }
        }

        // Check that all operations from the handled effects are covered
        if !self.allow_bodyless_annotations {
            let handled_ops: std::collections::HashSet<&str> =
                arms.iter().map(|a| a.node.op_name.as_str()).collect();
            for effect_ref in effect_names {
                if let Some(info) = self.resolve_effect(&effect_ref.name) {
                    let missing: Vec<_> = info
                        .ops
                        .iter()
                        .filter(|op| !handled_ops.contains(op.name.as_str()))
                        .map(|op| op.name.as_str())
                        .collect();
                    if !missing.is_empty() {
                        self.collected_diagnostics.push(Diagnostic::error_at(
                            effect_ref.span,
                            format!(
                                "{} is missing {} from effect '{}'",
                                handler_label(name),
                                missing.join(", "),
                                effect_ref.name,
                            ),
                        ));
                    }
                }
            }
        }

        // Collect free vars from frozen return type and needs effects as forall (polymorphic per usage).
        let mut forall = if let Some((ref param_ty, ref ret_ty)) = handler_return_type {
            let mut vars = Vec::new();
            crate::typechecker::collect_free_vars(param_ty, &mut vars);
            crate::typechecker::collect_free_vars(ret_ty, &mut vars);
            vars
        } else {
            vec![]
        };
        for entry in &all_handler_effs.effects {
            for t in &entry.args {
                crate::typechecker::collect_free_vars(t, &mut forall);
            }
        }

        // Build where_constraints map: (effect_name, param_index) -> trait constraints.
        // Links where clause type vars back to their position in the effect's type param list.
        let mut where_constraints: crate::typechecker::HandlerWhereConstraints =
            std::collections::HashMap::new();
        for bound in where_clause {
            if let Some((_, var_id)) = type_var_params.iter().find(|(n, _)| n == &bound.type_var) {
                // Find which effect and param index this var corresponds to
                for effect_ref in effect_names {
                    if let Some(info) = self.resolve_effect(&effect_ref.name) {
                        let canonical_effect =
                            self.resolved_effect_name(effect_ref.id, &effect_ref.name);
                        for (i, &param_id) in info.type_params.iter().enumerate() {
                            if let Some(mapped_ty) = handler_type_mapping.get(&param_id)
                                && matches!(mapped_ty, Type::Var(id) if *id == *var_id)
                            {
                                let entry = where_constraints
                                    .entry((canonical_effect.clone(), i))
                                    .or_default();
                                for tr in &bound.traits {
                                    let resolved_trait = self
                                        .resolve_trait_name(&tr.name)
                                        .unwrap_or_else(|| tr.name.clone());
                                    let extra_var_ids: Vec<u32> = tr
                                        .type_args
                                        .iter()
                                        .filter_map(|te| match te {
                                            crate::ast::TypeExpr::Var { name, .. } => {
                                                type_var_params
                                                    .iter()
                                                    .find(|(n, _)| n == name)
                                                    .map(|(_, id)| *id)
                                            }
                                            _ => None,
                                        })
                                        .collect();
                                    entry.push((resolved_trait, extra_var_ids));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Canonicalize effect names so they match canonical names in effect rows.
        let canonical_effects: Vec<String> = effect_names
            .iter()
            .map(|e| {
                self.resolve_effect(&e.name)
                    .and_then(|info| {
                        let short = e.name.rsplit('.').next().unwrap_or(&e.name);
                        info.source_module
                            .as_ref()
                            .map(|m| format!("{}.{}", m, short))
                    })
                    .unwrap_or_else(|| {
                        if let Some(m) = &self.current_module {
                            format!("{}.{}", m, e.name)
                        } else {
                            e.name.clone()
                        }
                    })
            })
            .collect();
        let applied_effects: Vec<EffectEntry> = effect_names
            .iter()
            .filter_map(|effect_ref| {
                let name = self.resolved_effect_name(effect_ref.id, &effect_ref.name);
                let info = self.effects.get(&name)?.clone();
                let mut args: Vec<Type> = info
                    .type_params
                    .iter()
                    .map(|param| {
                        handler_type_mapping
                            .get(param)
                            .cloned()
                            .unwrap_or(Type::Var(*param))
                    })
                    .collect();
                // A handler serves the operations whatever their callbacks
                // perform: what they do is passed on at each `with`.
                if info.callback_row.is_some() {
                    let tail = self.fresh_var();
                    args.push(crate::typechecker::callback_row_arg(EffectRow {
                        effects: vec![],
                        tails: vec![tail],
                    }));
                }
                Some(EffectEntry { name, args })
            })
            .collect();
        // The handled effects' type variables (`handler h for Fail a`) are
        // instantiated per use, like the rest of the handler's scheme. Ones
        // that belong to an enclosing signature are not: they are fixed
        // there.
        let applied_effects: Vec<EffectEntry> = applied_effects
            .into_iter()
            .map(|entry| EffectEntry {
                name: entry.name,
                args: entry.args.iter().map(|t| self.sub.apply(t)).collect(),
            })
            .collect();
        {
            let outer: std::collections::HashSet<u32> =
                saved_outer_named.values().copied().collect();
            let mut entry_vars = Vec::new();
            for entry in &applied_effects {
                for t in &entry.args {
                    crate::typechecker::collect_free_vars(t, &mut entry_vars);
                }
            }
            for var in entry_vars {
                if !outer.contains(&var) && !forall.contains(&var) {
                    forall.push(var);
                }
            }
        }
        for root in &resume_rest_roots {
            if !forall.contains(root) {
                forall.push(*root);
            }
        }
        let info = HandlerInfo {
            uniform,
            alternatives: vec![],
            resume_row: resume_rest_roots.first().copied(),
            resume_row_closed,
            effects: canonical_effects,
            effect_entries: applied_effects,
            return_type: handler_return_type,
            needs_effects: all_handler_effs.clone(),
            forall,
            arm_spans,
            where_constraints,
            source_module: self.current_module.clone(),
            built: false,
        };
        self.handlers.insert(name.into(), info.clone());
        if let Some(module) = &self.current_module {
            self.handlers.insert(format!("{}.{}", module, name), info);
        }

        // Build Handler type from the effects this handler handles and what
        // its arms perform, which the `with` installing it provides.
        // E.g. `handler h for Log` -> `Handler Log`
        // E.g. `handler h for State Int needs {IO}` -> `Handler (State Int) needs {IO}`
        // A handler serves the effect whatever its callbacks perform, so a
        // `Handler` type does not carry the callback row (`Handler Twice`).
        let handler_effect_types: Vec<Type> = effect_names
            .iter()
            .map(|e| {
                let mut type_args: Vec<Type> = self.convert_effect_ref_args(e, &mut vec![]);
                if type_args
                    .last()
                    .and_then(crate::typechecker::callback_row_of)
                    .is_some()
                {
                    type_args.pop();
                }
                Type::Con(self.canonical_effect_name(&e.name), type_args)
            })
            .collect();
        let handler_ty = Type::handler(handler_effect_types, all_handler_effs);

        // Put the handler name in the env so it can be referenced
        self.env.insert_with_def(
            name.into(),
            Scheme {
                forall: vec![],
                constraints: vec![],
                ty: handler_ty,
            },
            *def_id,
        );
        self.outer_named_type_vars = saved_outer_named;
        self.lsp.node_spans.insert(*def_id, *name_span);

        Ok(())
    }

    // --- Trait constraint checking ---
}

/// How errors name the handler `name`: a handler expression is registered
/// under a synthetic name (`__handler_expr_<id>`) that means nothing to the
/// user.
fn handler_label(name: &str) -> String {
    if name.starts_with("__handler_expr_") {
        "this handler expression".to_string()
    } else {
        format!("handler '{name}'")
    }
}
