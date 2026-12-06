use super::*;

impl Elaborator {
    /// Per-operation dict params for a handler arm, looked up by the arm's
    /// resolved (or qualified) effect and op name. Empty when the op has no
    /// `where` constraints of its own.
    pub(crate) fn op_dict_params_for_arm(&self, arm: &HandlerArm) -> Vec<(String, String)> {
        let effect = self
            .resolution
            .handler_arm(arm.id)
            .map(|r| r.effect.clone())
            .or_else(|| arm.qualifier.clone());
        self.op_dict_params_lookup(effect.as_deref(), &arm.op_name)
    }

    /// Per-operation dict params for an `op!` call site, looked up by the call's
    /// resolved (or qualified) effect and op name.
    pub(crate) fn op_dict_params_for_call(
        &self,
        node_id: crate::ast::NodeId,
        op_name: &str,
        qualifier: Option<&str>,
    ) -> Vec<(String, String)> {
        let effect = self
            .resolution
            .effect_call(node_id)
            .map(|r| r.effect.clone())
            .or_else(|| qualifier.map(str::to_string));
        self.op_dict_params_lookup(effect.as_deref(), op_name)
    }

    /// If `expr` is an App spine whose head is an `EffectCall` for an operation
    /// with its own `where` constraints, elaborate it and append the per-call
    /// dictionary arguments (outermost, so they follow the user args). Returns
    /// `None` for any other expression, leaving normal App elaboration to run.
    pub(crate) fn elaborate_effect_call_spine(&mut self, expr: &Expr) -> Option<Expr> {
        // Peel App nodes to find the EffectCall head and the user args (in order).
        let mut user_args: Vec<&Expr> = Vec::new();
        let mut current = expr;
        let (head, op_name, qualifier) = loop {
            match &current.kind {
                ExprKind::App { func, arg } => {
                    user_args.push(arg);
                    current = func;
                }
                ExprKind::EffectCall {
                    name, qualifier, ..
                } => {
                    break (current, name.clone(), qualifier.clone());
                }
                _ => return None,
            }
        };
        user_args.reverse();

        let op_pairs = self.op_dict_params_for_call(head.id, &op_name, qualifier.as_deref());
        if op_pairs.is_empty() {
            return None;
        }

        // Rebuild the call spine with elaborated head and user args.
        let mut result = self.elaborate_expr(head);
        for arg in &user_args {
            let elab_arg = self.elaborate_expr(arg);
            result = Expr::synth(
                expr.span,
                ExprKind::App {
                    func: Box::new(result),
                    arg: Box::new(elab_arg),
                },
            );
        }

        // Append a dict arg per op constraint, resolved from the EffectCall
        // node's evidence (the concrete type is known at the call site).
        let mut trait_occurrences: HashMap<&str, usize> = HashMap::new();
        for (trait_name, _) in &op_pairs {
            let occ = trait_occurrences.entry(trait_name.as_str()).or_insert(0);
            if let Some(dict_expr) = self.resolve_dict_nth(trait_name, head.id, head.span, *occ) {
                result = Expr::synth(
                    expr.span,
                    ExprKind::App {
                        func: Box::new(result),
                        arg: Box::new(dict_expr),
                    },
                );
            }
            *occ += 1;
        }
        Some(result)
    }

    pub(crate) fn op_dict_params_lookup(
        &self,
        effect: Option<&str>,
        op_name: &str,
    ) -> Vec<(String, String)> {
        let Some(effect) = effect else {
            return Vec::new();
        };
        self.op_dict_params
            .get(&(effect.to_string(), op_name.to_string()))
            .cloned()
            .unwrap_or_default()
    }

    /// Extract dict param info from a where clause: [(trait_name, type_var_name)]
    /// for traits that use dictionary dispatch (excludes Num/Eq which use BIFs).
    ///
    /// Note: trait type args (the `_` in the destructure) are intentionally not used here.
    /// Dict params are keyed by (trait_name, self_type_var) - one dict per constraint.
    /// The extra type args (e.g. `b` in `a: ConvertTo b`) are resolved separately
    /// through TraitEvidence when looking up which concrete dict to pass at call sites.
    pub(crate) fn dict_params_from_where(
        &self,
        where_clause: &[TraitBound],
    ) -> Vec<(String, String)> {
        let mut dict_params = Vec::new();
        for bound in where_clause {
            for tr in &bound.traits {
                if tr.name != "Num" && tr.name != "Eq" {
                    let resolved = self.resolved_trait_name(tr.id, &tr.name);
                    let suffix = String::new();
                    dict_params.push((resolved, format!("{}{}", bound.type_var, suffix)));
                }
            }
        }
        dict_params
    }

    /// Like [`dict_params_from_where`], but emits bounds that carry trait type
    /// arguments (multi-parameter traits, e.g. `field: ConvertTo out`) ahead of
    /// those that don't (e.g. `a: Show`). This mirrors the order in which the
    /// call site applies sub-dictionaries: `dict_for_type` ([`dict_resolve`])
    /// runs `param_constraints_by_var_with_args` before
    /// `param_constraints_by_var`, so a conditional impl's dict-constructor
    /// parameters must line up positionally with the args passed to it.
    ///
    /// Without this split, a where clause that *interleaves* the two kinds —
    /// `where {a: Show, field: ConvertTo out}` — builds a constructor
    /// `(__dict_Show_a, __dict_ConvertTo_field)` (source order) but is called
    /// with `(ConvertTo_field, Show_a)`, binding each dict to the wrong
    /// parameter — a runtime crash. The where-clause order matters for any impl
    /// mixing a single-param bound with a multi-param bound; impls whose bounds
    /// are all single-param (all in `param_constraints_by_var`) are unaffected.
    pub(crate) fn dict_params_from_where_call_order(
        &self,
        where_clause: &[TraitBound],
    ) -> Vec<(String, String)> {
        let mut with_args = Vec::new();
        let mut without_args = Vec::new();
        for bound in where_clause {
            for tr in &bound.traits {
                if tr.name == "Num" || tr.name == "Eq" {
                    continue;
                }
                let resolved = self.resolved_trait_name(tr.id, &tr.name);
                let suffix = String::new();
                let pair = (resolved, format!("{}{}", bound.type_var, suffix));
                if tr.type_args.is_empty() {
                    without_args.push(pair);
                } else {
                    with_args.push(pair);
                }
            }
        }
        with_args.extend(without_args);
        with_args
    }

    pub(crate) fn dict_params_from_where_apps(
        &self,
        where_apps: &[TraitApp],
    ) -> Vec<(String, String)> {
        let mut dict_params = Vec::new();
        for app in where_apps {
            if matches!(app.trait_name.as_str(), "Num" | "Eq") {
                continue;
            }
            let Some(TypeExpr::Var { name, .. }) = app.type_args.first() else {
                continue;
            };
            let resolved = self.resolved_trait_name(app.id, &app.trait_name);
            // `type_args[0]` is the self var; the determinant extras are the rest.
            let suffix = String::new();
            dict_params.push((resolved, format!("{}{}", name, suffix)));
        }
        dict_params
    }

    /// Set up `current_dict_params` from a where clause, saving the previous state.
    /// Returns the saved state to be restored later via `restore_dict_params`.
    pub(crate) fn setup_dict_params_from_pairs(
        &mut self,
        dict_params: &[(String, String)],
    ) -> (HashMap<String, String>, HashMap<(String, String), String>) {
        let saved = (
            std::mem::take(&mut self.current_dict_params),
            std::mem::take(&mut self.current_dict_params_by_var),
        );
        for (resolved, type_var) in dict_params {
            let bare = resolved.rsplit('.').next().unwrap_or(resolved);
            let param_name = format!("__dict_{}_{}", bare, type_var);
            self.current_dict_params
                .insert(resolved.clone(), param_name.clone());
            self.current_dict_params_by_var
                .insert((resolved.clone(), type_var.clone()), param_name);
        }
        saved
    }

    pub(crate) fn setup_dict_params(
        &mut self,
        where_clause: &[TraitBound],
    ) -> (HashMap<String, String>, HashMap<(String, String), String>) {
        let dict_params = self.dict_params_from_where(where_clause);
        self.setup_dict_params_from_pairs(&dict_params)
    }

    /// Add dict params on top of the current ones (without clearing), returning
    /// the prior maps so the caller can restore them. Used for handler arms
    /// nested inside a function whose own dict params must stay in scope.
    pub(crate) fn push_dict_params_from_pairs(
        &mut self,
        dict_params: &[(String, String)],
    ) -> (HashMap<String, String>, HashMap<(String, String), String>) {
        let saved = (
            self.current_dict_params.clone(),
            self.current_dict_params_by_var.clone(),
        );
        for (resolved, type_var) in dict_params {
            let bare = resolved.rsplit('.').next().unwrap_or(resolved);
            let param_name = format!("__dict_{}_{}", bare, type_var);
            self.current_dict_params
                .insert(resolved.clone(), param_name.clone());
            self.current_dict_params_by_var
                .insert((resolved.clone(), type_var.clone()), param_name);
        }
        saved
    }

    /// Restore `current_dict_params` from a previous `setup_dict_params` call.
    /// The dictionary parameters of a constrained local binding (`let f =
    /// value` or the local function `let f x = ...`), identified by the
    /// binding's own node so same-named bindings elsewhere don't match.
    pub(crate) fn let_dict_params_for(&self, binding_id: NodeId) -> Option<Vec<(String, String)>> {
        self.local_dict_params
            .get(&binding_id)
            .map(|info| info.params.clone())
    }

    /// The constrained local binding a reference refers to, if it refers to one.
    pub(crate) fn local_dict_info(
        &self,
        usage_id: NodeId,
    ) -> Option<&crate::typechecker::LetDictInfo> {
        let binding_id = self.local_binding_of.get(&usage_id)?;
        self.local_dict_params.get(binding_id)
    }

    /// Make a constrained local binding's dictionary parameters the current
    /// ones (keeping the enclosing function's visible: the binding may call
    /// helpers that need them) and return them as patterns, in order. The
    /// caller restores the previous ones with `restore_dict_params`.
    pub(crate) fn enter_let_dict_params(
        &mut self,
        dict_params: &[(String, String)],
        span: Span,
    ) -> Vec<Pat> {
        let mut pats = Vec::new();
        for (trait_name, type_var) in dict_params {
            let param_name = crate::ast::dict_param_name(trait_name, type_var);
            self.current_dict_params
                .insert(trait_name.clone(), param_name.clone());
            self.current_dict_params_by_var
                .insert((trait_name.clone(), type_var.clone()), param_name.clone());
            pats.push(Pat::Var {
                id: NodeId::fresh(),
                name: param_name,
                span,
            });
        }
        pats
    }

    pub(crate) fn restore_dict_params(
        &mut self,
        saved: (HashMap<String, String>, HashMap<(String, String), String>),
    ) {
        self.current_dict_params = saved.0;
        self.current_dict_params_by_var = saved.1;
    }
}
