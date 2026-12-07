use crate::ast::*;
use crate::formatter;
use crate::lexer::Lexer;
use crate::parser::Parser;
use crate::token::Span;

/// Parse source, format at given width, return the formatted string.
fn fmt(source: &str, width: usize) -> String {
    let tokens = Lexer::new(source).lex().unwrap();
    let mut parser = Parser::new(tokens);
    let program = parser.parse_program_annotated().unwrap();
    formatter::format(&program, width)
}

/// Try to parse and format; returns None if parsing fails.
fn try_fmt(source: &str, width: usize) -> Option<String> {
    let tokens = Lexer::new(source).lex().ok()?;
    let mut parser = Parser::new(tokens);
    let program = parser.parse_program_annotated().ok()?;
    Some(formatter::format(&program, width))
}

/// Parse source and return a normalized AST suitable for structural comparison.
/// Normalization zeroes out all NodeIds, Spans, dangling trivia, and other
/// metadata that is expected to differ between parses of semantically identical code.
fn try_parse_normalized(source: &str) -> Option<Vec<Decl>> {
    let tokens = Lexer::new(source).lex().ok()?;
    let mut parser = Parser::new(tokens);
    let mut decls = parser.parse_program().ok()?;
    normalize_decls(&mut decls);
    Some(decls)
}

#[test]
fn formats_callback_rows() {
    let src = "effect Twice {..r} {\n  fun twice : (Unit -> Int needs {..r}) -> Int\n}\n\n\
               fun go : Unit -> Int needs {Twice {Ask, ..e}, Log}\n";
    assert_eq!(fmt(src, 80), src);
    let normalized = try_parse_normalized(src).unwrap();
    assert_eq!(
        try_parse_normalized(&fmt(src, 80)).unwrap(),
        normalized
    );
}

#[test]
fn formats_plain_deriving_clause_unchanged() {
    assert_eq!(
        fmt("record User { id: Int } deriving (Generic, ToJson)\n", 80),
        "record User { id: Int } deriving (Generic, ToJson)\n"
    );
}

#[test]
fn formats_applied_deriving_clause() {
    assert_eq!(
        fmt(
            "record Users source { id: Int } deriving (Generic, Selectable User)\n",
            80
        ),
        "record Users source { id: Int } deriving (Generic, Selectable User)\n"
    );
    assert_eq!(
        fmt(
            "record Users source { id: Int } deriving (Selectable (Box Int))\n",
            80
        ),
        "record Users source { id: Int } deriving (Selectable (Box Int))\n"
    );
}

// ---------------------------------------------------------------------------
// AST normalization: replace all NodeId, Span, dangling trivia, and layout
// hints with dummy values so structural comparison ignores metadata.
// ---------------------------------------------------------------------------

const S: Span = Span { start: 0, end: 0 };
const NID: NodeId = NodeId(0);

fn normalize_decls(decls: &mut [Decl]) {
    // Sort imports the same way the formatter does (Std.* first, then rest, each sorted)
    // so that import reordering doesn't cause false AST diffs.
    let import_end = decls
        .iter()
        .position(|d| !matches!(d, Decl::Import { .. } | Decl::ModuleDecl { .. }))
        .unwrap_or(decls.len());
    decls[..import_end].sort_by(|a, b| {
        let key = |d: &Decl| match d {
            Decl::ModuleDecl { .. } => (0, String::new()),
            Decl::Import { module_path, .. } => {
                let path = module_path.join(".");
                let is_std = path.starts_with("Std");
                (if is_std { 1 } else { 2 }, path)
            }
            _ => (3, String::new()),
        };
        key(a).cmp(&key(b))
    });
    for d in decls.iter_mut() {
        normalize_decl(d);
    }
}

fn normalize_decl(d: &mut Decl) {
    match d {
        Decl::FunSignature {
            id,
            name_span,
            params,
            return_type,
            effects,
            effect_row_var,
            where_clause,
            annotations,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            for (_, te) in params.iter_mut() {
                normalize_type_expr(te);
            }
            normalize_type_expr(return_type);
            for er in effects.iter_mut() {
                normalize_effect_ref(er);
            }
            for (_, s) in effect_row_var.iter_mut() {
                *s = S;
            }
            for tb in where_clause.iter_mut() {
                normalize_trait_bound(tb);
            }
            for ann in annotations.iter_mut() {
                normalize_annotation(ann);
            }
        }
        Decl::FunBinding {
            id,
            name_span,
            params,
            guard,
            body,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            for p in params.iter_mut() {
                normalize_pat(p);
            }
            if let Some(g) = guard {
                normalize_expr(g);
            }
            normalize_expr(body);
        }
        Decl::TypeDef {
            id,
            name_span,
            variants,
            deriving,
            multiline,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            *multiline = false;
            normalize_derive_specs(deriving);
            for v in variants.iter_mut() {
                normalize_annotated(v, normalize_type_constructor);
            }
        }
        Decl::TypeAlias {
            id,
            name_span,
            body,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            normalize_type_expr(body);
        }
        Decl::RecordDef {
            id,
            name_span,
            fields,
            deriving,
            multiline,
            dangling_trivia,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            *multiline = false;
            dangling_trivia.clear();
            normalize_derive_specs(deriving);
            for f in fields.iter_mut() {
                normalize_annotated(f, |(_name, te)| normalize_type_expr(te));
            }
        }
        Decl::RecordBuilderDef {
            id,
            context_span,
            start_span,
            field_span,
            span,
            ..
        } => {
            *id = NID;
            *context_span = S;
            *start_span = S;
            *field_span = S;
            *span = S;
        }
        Decl::EffectDef {
            id,
            name_span,
            callback_row,
            operations,
            dangling_trivia,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            if let Some((_, row_span)) = callback_row {
                *row_span = S;
            }
            dangling_trivia.clear();
            for op in operations.iter_mut() {
                normalize_annotated(op, normalize_effect_op);
            }
        }
        Decl::NewEffect {
            id,
            name_span,
            source,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            normalize_effect_ref(source);
        }
        Decl::HandlerDef {
            id,
            name_span,
            body,
            recovered_arms,
            dangling_trivia,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            dangling_trivia.clear();
            for er in body.effects.iter_mut().chain(body.needs.iter_mut()) {
                normalize_effect_ref(er);
            }
            for tb in body.where_clause.iter_mut() {
                normalize_trait_bound(tb);
            }
            for arm in body.arms.iter_mut().chain(recovered_arms.iter_mut()) {
                normalize_annotated(arm, normalize_handler_arm);
            }
            if let Some(rc) = &mut body.return_clause {
                normalize_handler_arm(rc);
            }
        }
        Decl::TraitDef {
            id,
            name_span,
            supertraits,
            methods,
            dangling_trivia,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            dangling_trivia.clear();
            for tr in supertraits.iter_mut() {
                tr.id = NID;
                tr.span = S;
            }
            for m in methods.iter_mut() {
                normalize_annotated(m, normalize_trait_method);
            }
        }
        Decl::ImplDef {
            id,
            trait_name_span,
            trait_type_args,
            target_type_span,
            target_type_expr,
            where_clause,
            needs,
            methods,
            dangling_trivia,
            span,
            ..
        } => {
            *id = NID;
            *trait_name_span = S;
            *target_type_span = S;
            *span = S;
            dangling_trivia.clear();
            for te in trait_type_args.iter_mut() {
                normalize_type_expr(te);
            }
            if let Some(target_type_expr) = target_type_expr {
                normalize_type_expr(target_type_expr);
            }
            for tb in where_clause.iter_mut() {
                normalize_trait_bound(tb);
            }
            for er in needs.iter_mut() {
                normalize_effect_ref(er);
            }
            for m in methods.iter_mut() {
                normalize_annotated(m, normalize_impl_method);
            }
        }
        Decl::Import {
            id,
            module_path,
            alias,
            exposing,
            span,
            ..
        } => {
            *id = NID;
            *span = S;
            if alias.as_ref() == module_path.last() {
                *alias = None;
            }
            match exposing {
                Some(Exposing::Items(items)) => {
                    for item in items {
                        item.span = S;
                    }
                }
                Some(Exposing::All { span, .. }) => {
                    *span = S;
                }
                None => {}
            }
        }
        Decl::ModuleDecl { id, span, .. } => {
            *id = NID;
            *span = S;
        }
        Decl::DictConstructor {
            id,
            super_dicts,
            methods,
            span,
            ..
        } => {
            *id = NID;
            *span = S;
            for d in super_dicts.iter_mut() {
                normalize_expr(d);
            }
            for m in methods.iter_mut() {
                normalize_expr(m);
            }
        }
    }
}

fn normalize_derive_specs(specs: &mut [DeriveSpec]) {
    for spec in specs {
        spec.trait_name_span = S;
        spec.span = S;
        for arg in &mut spec.type_args {
            normalize_type_expr(arg);
        }
    }
}

fn normalize_expr(e: &mut Expr) {
    e.id = NID;
    e.span = S;
    normalize_expr_kind(&mut e.kind);
}

fn normalize_expr_kind(ek: &mut ExprKind) {
    match ek {
        ExprKind::Lit { .. } | ExprKind::Var { .. } | ExprKind::Constructor { .. } => {}
        ExprKind::App { func, arg } => {
            normalize_expr(func);
            normalize_expr(arg);
        }
        ExprKind::BinOp { left, right, .. } => {
            normalize_expr(left);
            normalize_expr(right);
        }
        ExprKind::UnaryMinus { expr } => normalize_expr(expr),
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
            multiline,
        } => {
            *multiline = false;
            normalize_expr(cond);
            normalize_expr(then_branch);
            normalize_expr(else_branch);
        }
        ExprKind::Case {
            scrutinee,
            arms,
            dangling_trivia,
        } => {
            normalize_expr(scrutinee);
            for arm in arms.iter_mut() {
                normalize_annotated(arm, normalize_case_arm);
            }
            dangling_trivia.clear();
        }
        ExprKind::Block {
            stmts,
            dangling_trivia,
        } => {
            for stmt in stmts.iter_mut() {
                normalize_annotated(stmt, normalize_stmt);
            }
            dangling_trivia.clear();
        }
        ExprKind::Lambda { params, body } => {
            for p in params.iter_mut() {
                normalize_pat(p);
            }
            normalize_expr(body);
        }
        ExprKind::FieldAccess { expr, .. } => normalize_expr(expr),
        ExprKind::RecordCreate { fields, .. } | ExprKind::AnonRecordCreate { fields } => {
            for (_, s, e) in fields.iter_mut() {
                *s = S;
                normalize_expr(e);
            }
        }
        ExprKind::RecordBuild {
            context_span,
            record_span,
            fields,
            ..
        } => {
            *context_span = S;
            if let Some(span) = record_span {
                *span = S;
            }
            for (_, s, e) in fields.iter_mut() {
                *s = S;
                normalize_expr(e);
            }
        }
        ExprKind::RecordUpdate { record, fields, .. } => {
            normalize_expr(record);
            for (_, s, e) in fields.iter_mut() {
                *s = S;
                normalize_expr(e);
            }
        }
        ExprKind::EffectCall { args, .. } => {
            for a in args.iter_mut() {
                normalize_expr(a);
            }
        }
        ExprKind::With { expr, handler } => {
            normalize_expr(expr);
            normalize_handler(handler);
        }
        ExprKind::Resume { value } => normalize_expr(value),
        ExprKind::Tuple { elements } => {
            for e in elements.iter_mut() {
                normalize_expr(e);
            }
        }
        ExprKind::QualifiedName { .. } | ExprKind::DictRef { .. } => {}
        ExprKind::Do {
            bindings,
            success,
            else_arms,
            dangling_trivia,
        } => {
            for (p, e) in bindings.iter_mut() {
                normalize_pat(p);
                normalize_expr(e);
            }
            normalize_expr(success);
            for arm in else_arms.iter_mut() {
                normalize_annotated(arm, normalize_case_arm);
            }
            dangling_trivia.clear();
        }
        ExprKind::Receive {
            arms,
            after_clause,
            dangling_trivia,
        } => {
            for arm in arms.iter_mut() {
                normalize_annotated(arm, normalize_case_arm);
            }
            if let Some((timeout, body)) = after_clause {
                normalize_expr(timeout);
                normalize_expr(body);
            }
            dangling_trivia.clear();
        }
        ExprKind::Ascription { expr, type_expr } => {
            normalize_expr(expr);
            normalize_type_expr(type_expr);
        }
        ExprKind::Pipe {
            segments,
            multiline,
        } => {
            *multiline = false;
            for seg in segments.iter_mut() {
                normalize_annotated(seg, normalize_expr);
            }
        }
        ExprKind::BinOpChain {
            segments,
            multiline,
            ..
        } => {
            *multiline = false;
            for seg in segments.iter_mut() {
                normalize_annotated(seg, normalize_expr);
            }
        }
        ExprKind::PipeBack { segments } | ExprKind::ComposeForward { segments } => {
            for seg in segments.iter_mut() {
                normalize_annotated(seg, normalize_expr);
            }
        }
        ExprKind::Cons { head, tail } => {
            normalize_expr(head);
            normalize_expr(tail);
        }
        ExprKind::ListLit {
            elements,
            dangling_trivia,
        } => {
            dangling_trivia.clear();
            for e in elements.iter_mut() {
                normalize_annotated(e, normalize_expr);
            }
        }
        ExprKind::StringInterp { parts, .. } => {
            for part in parts.iter_mut() {
                if let StringPart::Expr(e) = part {
                    normalize_expr(e);
                }
            }
        }
        ExprKind::ListComprehension { body, qualifiers } => {
            normalize_expr(body);
            for q in qualifiers.iter_mut() {
                match q {
                    ComprehensionQualifier::Generator(p, e) | ComprehensionQualifier::Let(p, e) => {
                        normalize_pat(p);
                        normalize_expr(e);
                    }
                    ComprehensionQualifier::Guard(e) => normalize_expr(e),
                }
            }
        }
        ExprKind::HandlerExpr { body } => {
            for arm in body.arms.iter_mut() {
                normalize_annotated(arm, normalize_handler_arm);
            }
            if let Some(rc) = &mut body.return_clause {
                normalize_handler_arm(rc);
            }
        }
        ExprKind::DictMethodAccess { dict, .. } | ExprKind::DictSuperAccess { dict, .. } => {
            normalize_expr(dict)
        }
        ExprKind::ForeignCall { args, .. } => {
            for a in args.iter_mut() {
                normalize_expr(a);
            }
        }
        ExprKind::BitString { segments } => {
            for seg in segments.iter_mut() {
                normalize_expr(&mut seg.value);
                seg.span = S;
                if let Some(size) = &mut seg.size {
                    normalize_expr(size);
                }
            }
        }
    }
}

fn normalize_pat(p: &mut Pat) {
    match p {
        Pat::Wildcard { id, span } => {
            *id = NID;
            *span = S;
        }
        Pat::Var { id, span, .. } => {
            *id = NID;
            *span = S;
        }
        Pat::Lit { id, span, .. } => {
            *id = NID;
            *span = S;
        }
        Pat::Constructor { id, args, span, .. } => {
            *id = NID;
            *span = S;
            for a in args.iter_mut() {
                normalize_pat(a);
            }
        }
        Pat::Record {
            id, fields, span, ..
        } => {
            *id = NID;
            *span = S;
            for (_, alias) in fields.iter_mut() {
                if let Some(p) = alias {
                    normalize_pat(p);
                }
            }
        }
        Pat::AnonRecord {
            id, fields, span, ..
        } => {
            *id = NID;
            *span = S;
            for (_, alias) in fields.iter_mut() {
                if let Some(p) = alias {
                    normalize_pat(p);
                }
            }
        }
        Pat::Tuple { id, elements, span } => {
            *id = NID;
            *span = S;
            for e in elements.iter_mut() {
                normalize_pat(e);
            }
        }
        Pat::StringPrefix { id, rest, span, .. } => {
            *id = NID;
            *span = S;
            normalize_pat(rest);
        }
        Pat::ListPat { id, elements, span } => {
            *id = NID;
            *span = S;
            for e in elements {
                normalize_pat(e);
            }
        }
        Pat::ConsPat {
            id,
            head,
            tail,
            span,
        } => {
            *id = NID;
            *span = S;
            normalize_pat(head);
            normalize_pat(tail);
        }
        Pat::Or { id, patterns, span } => {
            *id = NID;
            *span = S;
            for p in patterns {
                normalize_pat(p);
            }
        }
        Pat::BitStringPat { id, segments, span } => {
            *id = NID;
            *span = S;
            for seg in segments.iter_mut() {
                normalize_pat(&mut seg.value);
                seg.span = S;
                if let Some(size) = &mut seg.size {
                    normalize_expr(size);
                }
            }
        }
    }
}

fn normalize_stmt(s: &mut Stmt) {
    match s {
        Stmt::Let {
            pattern,
            annotation,
            value,
            span,
            ..
        } => {
            *span = S;
            normalize_pat(pattern);
            if let Some(te) = annotation {
                normalize_type_expr(te);
            }
            normalize_expr(value);
        }
        Stmt::LetFun {
            id,
            name_span,
            params,
            guard,
            body,
            span,
            ..
        } => {
            *id = NID;
            *name_span = S;
            *span = S;
            for p in params.iter_mut() {
                normalize_pat(p);
            }
            if let Some(g) = guard {
                normalize_expr(g);
            }
            normalize_expr(body);
        }

        Stmt::Expr(e) => normalize_expr(e),
    }
}

fn normalize_type_expr(te: &mut TypeExpr) {
    match te {
        TypeExpr::Named { span, .. } | TypeExpr::Var { span, .. } => *span = S,
        TypeExpr::App {
            func, arg, span, ..
        } => {
            *span = S;
            normalize_type_expr(func);
            normalize_type_expr(arg);
        }
        TypeExpr::Arrow {
            from,
            to,
            effects,
            effect_row_var,
            span,
            ..
        } => {
            *span = S;
            normalize_type_expr(from);
            normalize_type_expr(to);
            for er in effects.iter_mut() {
                normalize_effect_ref(er);
            }
            for (_, s) in effect_row_var.iter_mut() {
                *s = S;
            }
        }
        TypeExpr::Record {
            fields,
            multiline,
            span,
            ..
        } => {
            *span = S;
            *multiline = false;
            for (_, te) in fields.iter_mut() {
                normalize_type_expr(te);
            }
        }
        TypeExpr::Labeled { inner, span, .. } => {
            *span = S;
            normalize_type_expr(inner);
        }
        TypeExpr::HandlerNeeds {
            handler,
            effects,
            effect_row_var,
            span,
            ..
        } => {
            *span = S;
            normalize_type_expr(handler);
            for er in effects.iter_mut() {
                normalize_effect_ref(er);
            }
            for (_, s) in effect_row_var.iter_mut() {
                *s = S;
            }
        }
    }
}

fn normalize_case_arm(arm: &mut CaseArm) {
    arm.span = S;
    normalize_pat(&mut arm.pattern);
    if let Some(g) = &mut arm.guard {
        normalize_expr(g);
    }
    normalize_expr(&mut arm.body);
}

fn normalize_handler_arm(arm: &mut HandlerArm) {
    arm.id = NID;
    arm.span = S;
    for pat in arm.params.iter_mut() {
        normalize_pat(pat);
    }
    normalize_expr(&mut arm.body);
    if let Some(ref mut fb) = arm.finally_block {
        normalize_expr(fb);
    }
}

fn normalize_effect_op(op: &mut EffectOp) {
    op.span = S;
    for (_, te) in op.params.iter_mut() {
        normalize_type_expr(te);
    }
    normalize_type_expr(&mut op.return_type);
    for er in op.effects.iter_mut() {
        normalize_effect_ref(er);
    }
    for (_, s) in op.effect_row_var.iter_mut() {
        *s = S;
    }
}

fn normalize_handler(h: &mut Handler) {
    match h {
        Handler::Named(named) => {
            named.id = NID;
            named.span = S;
        }
        Handler::Inline {
            items,
            dangling_trivia,
            ..
        } => {
            for ann in items.iter_mut() {
                normalize_annotated(ann, |item| match item {
                    HandlerItem::Named(r) => {
                        r.id = NID;
                        r.span = S;
                    }
                    HandlerItem::Arm(arm) | HandlerItem::Return(arm) => normalize_handler_arm(arm),
                });
            }
            dangling_trivia.clear();
        }
    }
}

fn normalize_effect_ref(er: &mut EffectRef) {
    er.id = NodeId(0);
    er.span = S;
    for te in er.type_args.iter_mut() {
        normalize_type_expr(te);
    }
    if let Some(row) = &mut er.callback_row {
        row.span = S;
        row.effects.iter_mut().for_each(normalize_effect_ref);
        for (_, span) in row.row_vars.iter_mut() {
            *span = S;
        }
    }
}

fn normalize_trait_bound(tb: &mut TraitBound) {
    for tr in tb.traits.iter_mut() {
        tr.id = NodeId(0);
        tr.span = S;
        for te in tr.type_args.iter_mut() {
            normalize_type_expr(te);
        }
    }
}

fn normalize_annotation(ann: &mut Annotation) {
    ann.name_span = S;
    ann.span = S;
}

fn normalize_trait_method(m: &mut TraitMethod) {
    m.span = S;
    for (_, te) in m.params.iter_mut() {
        normalize_type_expr(te);
    }
    normalize_type_expr(&mut m.return_type);
    if let Some(default) = m.default_body.as_mut() {
        default.name_span = S;
        for p in default.params.iter_mut() {
            normalize_pat(p);
        }
        normalize_expr(&mut default.body);
    }
}

fn normalize_impl_method(m: &mut ImplMethod) {
    m.name_span = S;
    for p in m.params.iter_mut() {
        normalize_pat(p);
    }
    normalize_expr(&mut m.body);
}

fn normalize_type_constructor(tc: &mut TypeConstructor) {
    tc.id = NID;
    tc.span = S;
    for (_, te) in tc.fields.iter_mut() {
        normalize_type_expr(te);
    }
}

fn normalize_annotated<T>(a: &mut Annotated<T>, f: impl FnOnce(&mut T)) {
    f(&mut a.node);
    // Annotated::PartialEq already ignores trivia, but clear for consistency
    a.leading_trivia.clear();
    a.trailing_comment = None;
    a.trailing_trivia.clear();
}

/// Format at default width (80).
fn fmt80(source: &str) -> String {
    fmt(source, 80)
}

// --- Fun bindings ---

/// A handler type's `needs` round-trips: as is after a signature's
/// arrow, in parentheses as a type argument or where the arrow has its own.
#[test]
fn handler_type_needs_round_trip() {
    let src = "fun mk : Int -> Handler Log needs {IO}\n\
               \n\
               fun both : Unit -> (Handler Log needs {IO}) needs {Ref}\n\
               \n\
               fun many : List (Handler Log needs {..e}) -> Int needs {..e}\n\
               \n\
               fun cb : (Int -> (Handler Log needs {IO}) needs {Ref}) -> Int\n";
    let out = fmt80(src);
    assert_eq!(out, src);
    assert_eq!(try_parse_normalized(&out), try_parse_normalized(src));
}

#[test]
fn fun_binding_short_stays_on_one_line() {
    assert_eq!(fmt80("add x y = x + y"), "add x y = x + y\n");
}

#[test]
fn fun_binding_long_breaks_after_eq() {
    let src = "process_all_the_things x y z = some_very_long_function_name x y z";
    let result = fmt(src, 40);
    assert_eq!(
        result,
        "process_all_the_things x y z =\n  some_very_long_function_name x y z\n"
    );
}

#[test]
fn fun_binding_block_body_stays_on_eq_line() {
    let src = "process path = {\n  log! path\n}";
    assert_eq!(fmt80(src), "process path = {\n  log! path\n}\n");
}

#[test]
fn fun_binding_case_body_stays_on_eq_line() {
    let src = "dispatch shape = case shape {\n  Circle(r) -> r\n  Point -> 0.0\n}";
    assert_eq!(
        fmt80(src),
        "dispatch shape = case shape {\n  Circle r -> r\n  Point -> 0.0\n}\n"
    );
}

#[test]
fn case_scrutinee_application_stays_parseable_when_long() {
    let src = "decode rows = case load_rel_entries conn prepared.relations rows slots {\n  Err err -> Err err\n  Ok entries -> decode_rows prepared.decode (Core.rel_data_of entries) rows\n}";
    let formatted = fmt(src, 60);
    assert!(
        formatted.contains("case load_rel_entries conn prepared.relations rows slots {"),
        "case scrutinee application should stay attached: {}",
        formatted
    );
    assert_eq!(try_parse_normalized(src), try_parse_normalized(&formatted));
}

#[test]
fn long_application_with_list_breaks_after_equals_first() {
    let src = "router req = choose [static_dir \"/static\" \"src/static\", mount \"/timing\" Timing.app, fun r -> home r] req with {fs}";
    let formatted = fmt(src, 60);
    assert!(
        formatted.contains("router req =\n  choose"),
        "application should break after = before breaking arguments: {}",
        formatted
    );
    assert!(
        !formatted.contains("router req = choose\n"),
        "application must not leave the head on the = line: {}",
        formatted
    );
    assert_eq!(try_parse_normalized(src), try_parse_normalized(&formatted));
}

// --- Let statements (inside blocks) ---

#[test]
fn let_stmt_short_stays_on_one_line() {
    let src = "main () = {\n  let x = 42\n}";
    assert_eq!(fmt80(src), "main () = {\n  let x = 42\n}\n");
}

#[test]
fn let_stmt_long_breaks_after_eq() {
    let src = "main () = {\n  let result = some_very_long_function applied_to arguments\n}";
    let result = fmt(src, 40);
    assert_eq!(
        result,
        "main () = {\n  let result =\n    some_very_long_function\n      applied_to\n      arguments\n}\n"
    );
}

// --- Pipes ---

#[test]
fn pipe_short_stays_on_one_line() {
    assert_eq!(fmt80("f x = x |> add 1"), "f x = x |> add 1\n");
}

#[test]
fn pipe_long_breaks_per_segment() {
    let src = "f x = x |> add 1 |> multiply 2 |> subtract 3 |> divide 4 |> negate";
    let result = fmt(src, 40);
    assert!(result.contains("|> add 1\n"));
    assert!(result.contains("|> multiply 2\n"));
}

#[test]
fn pipe_multiline_preserved() {
    // User explicitly put |> on new lines - should stay multi-line
    let src = "f x = x\n  |> add 1\n  |> double";
    let result = fmt80(src);
    assert!(result.contains("|> add 1\n"));
    assert!(result.contains("|> double\n"));
}

#[test]
fn pipe_with_comments_stays_multiline() {
    let src = "f x = x\n  # before pipe\n  |> add 1\n  |> double";
    let result = fmt80(src);
    assert!(result.contains("# before pipe\n"));
    assert!(result.contains("|> add 1\n"));
}

#[test]
fn pipe_map_lambda_with_record_build_stays_attached_to_map() {
    let src = "build_insertable_sesh_gear n = n |> Gear.gear_ids |> List.map (fun gear_id -> build Db.Insert SeshGearRow { id: Db.insert_auto, sesh_id: Db.insert_value sesh_id, gear_id: Db.insert_value gear_id, })";
    let result = fmt(src, 80);
    assert!(
        result.contains("|> List.map (fun gear_id -> build Db.Insert SeshGearRow {"),
        "lambda argument should stay attached to List.map: {}",
        result
    );
    assert!(
        !result.contains("|> List.map\n"),
        "List.map should not be split from its lambda argument: {}",
        result
    );
    assert_eq!(try_parse_normalized(src), try_parse_normalized(&result));
}

// --- If-then-else ---

#[test]
fn if_short_stays_on_one_line() {
    assert_eq!(
        fmt80("pick x = if x > 0 then x else -x"),
        "pick x = if x > 0 then x else -x\n"
    );
}

#[test]
fn if_long_breaks_before_else() {
    let src = "pick x = if some_long_condition x then some_long_result x else other_long_result x";
    let result = fmt(src, 50);
    assert!(result.contains("then"), "result: {}", result);
    assert!(
        result.contains("\n  else") || result.contains("\nelse"),
        "result: {}",
        result
    );
}

// --- Blocks ---

#[test]
fn block_preserves_braces() {
    let src = "main () = {\n  println \"hello\"\n}";
    assert_eq!(fmt80(src), "main () = {\n  println \"hello\"\n}\n");
}

#[test]
fn block_with_multiple_stmts() {
    let src = "main () = {\n  let x = 1\n  println x\n}";
    assert_eq!(fmt80(src), "main () = {\n  let x = 1\n  println x\n}\n");
}

// --- Comments ---

#[test]
fn trailing_comment_preserved() {
    assert_eq!(fmt80("x () = 42 # the answer"), "x () = 42 # the answer\n");
}

#[test]
fn leading_comment_preserved() {
    assert_eq!(fmt80("# a comment\nx () = 42"), "# a comment\nx () = 42\n");
}

#[test]
fn list_comment_before_first_item_preserved() {
    assert_eq!(
        fmt80("xs () = [\n  # before first\n  1\n]"),
        "xs () = [\n  # before first\n  1,\n]\n"
    );
}

#[test]
fn list_comment_between_items_preserved() {
    assert_eq!(
        fmt80("xs () = [1,\n  # before second\n  2]"),
        "xs () = [\n  1,\n  # before second\n  2,\n]\n"
    );
}

#[test]
fn list_dangling_comment_before_close_preserved() {
    assert_eq!(
        fmt80("xs () = [\n  # empty\n]"),
        "xs () = [\n  # empty\n]\n"
    );
}

#[test]
fn list_trailing_comments_on_elements_and_commas_preserved() {
    assert_eq!(
        fmt80("xs () = [1, # one\n  2 # two\n]"),
        "xs () = [\n  1, # one\n  2, # two\n]\n"
    );
}

#[test]
fn commented_choose_application_preserves_comments_and_reparses() {
    let src = "fun router : Request -> Response needs {RequestParserConfig}\nrouter req = choose [\n  # static_dir \"/static\" \"src/static\",\n  # mount \"/timing\" Timing.app,\n  fun r -> home r,\n] req with {fs}";
    let formatted = fmt(src, 80);
    assert!(
        formatted.contains("router req =\n  choose"),
        "application should break after = before breaking list: {}",
        formatted
    );
    assert!(
        formatted.contains("# static_dir \"/static\" \"src/static\","),
        "first comment was dropped: {}",
        formatted
    );
    assert!(
        formatted.contains("# mount \"/timing\" Timing.app,"),
        "second comment was dropped: {}",
        formatted
    );
    assert_eq!(try_parse_normalized(src), try_parse_normalized(&formatted));
}

// --- Fun signatures ---

#[test]
fn fun_sig_short_stays_on_one_line() {
    assert_eq!(
        fmt80("fun add : Int -> Int -> Int"),
        "fun add : Int -> Int -> Int\n"
    );
}

#[test]
fn fun_sig_with_needs_stays_on_one_line() {
    assert_eq!(
        fmt80("fun process : String -> Unit needs {Log}"),
        "fun process : String -> Unit needs {Log}\n"
    );
}

#[test]
fn fun_sig_long_breaks_needs() {
    let src =
        "fun process_everything : String -> Int -> Result String Error needs {Log, Actor, Process}";
    let result = fmt(src, 60);
    // needs clause should break to next line
    assert!(result.contains("\n  needs {"), "result: {}", result);
}

#[test]
fn fun_sig_long_arrow_chain_breaks_arrows() {
    assert_eq!(
        fmt80(
            "pub fun table_as : String -> Table table row insert required_cols optional_cols -> Table table row insert required_cols optional_cols"
        ),
        "pub fun table_as :\n     String\n  -> Table table row insert required_cols optional_cols\n  -> Table table row insert required_cols optional_cols\n"
    );
}

#[test]
fn fun_sig_long_name_breaks_after_colon() {
    let src = "fun stream_multipart_part : MultipartOptions -> String -> MultipartStreamState -> acc -> (String -> String -> acc -> Result acc MultipartError) -> (MultipartFilePart -> acc -> Result (acc, Handler MultipartSink) MultipartError) -> Result (MultipartStreamState, acc) MultipartError needs {BodyReader}";
    assert_eq!(
        fmt(src, 80),
        "fun stream_multipart_part :\n     MultipartOptions\n  -> String\n  -> MultipartStreamState\n  -> acc\n  -> (String -> String -> acc -> Result acc MultipartError)\n  -> (MultipartFilePart -> acc -> Result (acc, Handler MultipartSink) MultipartError)\n  -> Result (MultipartStreamState, acc) MultipartError\n  needs {BodyReader}\n"
    );
}

#[test]
fn fun_sig_broken_header_keeps_flat_arrow_chain_at_two_spaces() {
    let src =
        "pub fun form_values_with : UrlEncodedOptions -> Request -> Result FormValues FormError";
    assert_eq!(
        fmt(src, 80),
        "pub fun form_values_with :\n  UrlEncodedOptions -> Request -> Result FormValues FormError\n"
    );
}

#[test]
fn fun_sig_breaks_bonus_clause_before_arrow_chain() {
    let src = "fun table_as : String -> Table table row insert required_cols optional_cols needs {Log, Process}";
    let result = fmt(src, 80);
    assert!(
        result.starts_with(
            "fun table_as : String -> Table table row insert required_cols optional_cols\n  needs {"
        ),
        "result: {}",
        result
    );
}

// --- Application ---

#[test]
fn app_short_stays_on_one_line() {
    assert_eq!(fmt80("f x = call a b c"), "f x = call a b c\n");
}

#[test]
fn app_long_breaks_as_multiline_call() {
    let src = "f x = some_long_function first_argument second_argument third_argument";
    assert_eq!(
        fmt(src, 40),
        "f x =\n  some_long_function\n    first_argument\n    second_argument\n    third_argument\n"
    );
}

#[test]
fn app_with_many_lambda_args_breaks_as_multiline_call() {
    let src = "gear_seshes = Db.has_many_through sesh_gear seshes sesh_row (fun g -> g.id) (fun sg -> sg.gear_id) (fun sg -> sg.sesh_id) (fun s -> s.id)";
    assert_eq!(
        fmt(src, 80),
        "gear_seshes =\n  Db.has_many_through\n    sesh_gear\n    seshes\n    sesh_row\n    (fun g -> g.id)\n    (fun sg -> sg.gear_id)\n    (fun sg -> sg.sesh_id)\n    (fun s -> s.id)\n"
    );
}

#[test]
fn app_nested_calls_parenthesized() {
    assert_eq!(
        fmt80("f x = call a (call b) (call c)"),
        "f x = call a (call b) (call c)\n"
    );
}

#[test]
fn field_access_on_application_keeps_parens() {
    // `.sql` binds tighter than application, so the parens around the call are
    // required: without them this reparses as `println (users_query (().sql))`.
    assert_eq!(
        fmt80("f x = println (users_query ()).sql"),
        "f x = println (users_query ()).sql\n"
    );
}

#[test]
fn field_access_on_plain_var_stays_unparenthesized() {
    assert_eq!(
        fmt80("f x = println user.name"),
        "f x = println user.name\n"
    );
}

// --- Records ---

#[test]
fn record_create_short_stays_on_one_line() {
    assert_eq!(
        fmt80("f x = User { name: x, age: 30 }"),
        "f x = User { name: x, age: 30 }\n"
    );
}

#[test]
fn qualified_record_create_preserves_qualifier() {
    assert_eq!(
        fmt80("f x = Http.Request { method: \"GET\" }"),
        "f x = Http.Request { method: \"GET\" }\n"
    );
}

#[test]
fn qualified_record_create_preserves_repeated_last_segment() {
    assert_eq!(
        fmt80("f x = Bar.Bar { value: 1 }"),
        "f x = Bar.Bar { value: 1 }\n"
    );
}

#[test]
fn multi_segment_qualified_record_create_preserves_qualifier() {
    assert_eq!(
        fmt80("f x = SagaHttp.Http.Request { method: \"GET\" }"),
        "f x = SagaHttp.Http.Request { method: \"GET\" }\n"
    );
}

#[test]
fn record_create_long_breaks_fields() {
    let src = "f x = SomeRecord { first_field: some_long_value, second_field: another_long_value }";
    let result = fmt(src, 50);
    assert!(result.contains("SomeRecord {\n"), "result: {}", result);
    assert!(result.contains("  first_field:"), "result: {}", result);
}

#[test]
fn record_update_short_stays_on_one_line() {
    assert_eq!(fmt80("f u = { u | age: 31 }"), "f u = { u | age: 31 }\n");
}

#[test]
fn record_update_long_breaks_fields() {
    let src = "f u = { u | age: some_very_long_expression, name: another_very_long_expression }";
    let result = fmt(src, 40);
    assert!(result.contains("{ u |"), "result: {}", result);
    assert!(result.contains("  age:"), "result: {}", result);
}

// --- Record definitions ---

#[test]
fn record_def_short_stays_on_one_line() {
    assert_eq!(
        fmt80("record Point { x: Int, y: Int }"),
        "record Point { x: Int, y: Int }\n"
    );
}

#[test]
fn record_def_multiline_preserved() {
    let src = "record User {\n  name: String,\n  age: Int,\n}";
    let result = fmt80(src);
    assert!(
        result.contains("record User {\n"),
        "should stay multiline: {}",
        result
    );
    assert!(result.contains("  name: String,\n"), "result: {}", result);
}

// --- Type definitions ---

#[test]
fn type_def_short_stays_on_one_line() {
    assert_eq!(
        fmt80("type Color = Red | Green | Blue"),
        "type Color = Red | Green | Blue\n"
    );
}

#[test]
fn type_def_multiline_preserved() {
    let src = "type Tree =\n  | Empty\n  | Node(Tree, Int, Tree)";
    let result = fmt80(src);
    assert!(
        result.contains("type Tree =\n"),
        "should stay multiline: {}",
        result
    );
    assert!(result.contains("  | Empty\n"), "result: {}", result);
}

#[test]
fn type_alias_simple_round_trip() {
    assert_eq!(
        fmt80("type alias UserId = Int"),
        "type alias UserId = Int\n"
    );
}

#[test]
fn type_alias_parameterized_round_trip() {
    assert_eq!(
        fmt80("type alias Bag a = List a"),
        "type alias Bag a = List a\n"
    );
}

#[test]
fn type_alias_pub_round_trip() {
    assert_eq!(
        fmt80("pub type alias ApiResult a = Result a String"),
        "pub type alias ApiResult a = Result a String\n"
    );
}

// --- Lists ---

#[test]
fn list_short_stays_on_one_line() {
    assert_eq!(fmt80("f x = [1, 2, 3]"), "f x = [1, 2, 3]\n");
}

#[test]
fn list_long_breaks_elements() {
    let src = "f x = [some_long_name, another_long_name, yet_another_long_name, final_name]";
    let result = fmt(src, 40);
    assert!(result.contains("[\n"), "result: {}", result);
    assert!(result.contains("  some_long_name,\n"), "result: {}", result);
}

#[test]
fn list_empty() {
    assert_eq!(fmt80("f x = []"), "f x = []\n");
}

// --- Tuples ---

#[test]
fn tuple_short_stays_on_one_line() {
    assert_eq!(fmt80("f x = (1, 2, 3)"), "f x = (1, 2, 3)\n");
}

#[test]
fn tuple_long_breaks_elements() {
    let src = "f x = (some_long_name, another_long_name, yet_another_long_name)";
    let result = fmt(src, 40);
    assert!(result.contains("(\n"), "result: {}", result);
    assert!(result.contains("  some_long_name,\n"), "result: {}", result);
}

// --- Binary operators ---

#[test]
fn binop_short_stays_on_one_line() {
    assert_eq!(fmt80("f x = a + b + c"), "f x = a + b + c\n");
}

#[test]
fn binop_long_breaks_before_operator() {
    let src = "f x = some_long_name + another_long_name + yet_another_long_name + final_name";
    let result = fmt(src, 40);
    assert!(
        result.contains("\n+ another_long_name") || result.contains("\n  + another_long_name"),
        "result: {}",
        result
    );
}

#[test]
fn binop_mixed_operators_not_flattened() {
    // a + b * c should NOT flatten - different operators
    assert_eq!(fmt80("f x = a + b * c"), "f x = a + b * c\n");
}

// --- With expressions ---

#[test]
fn with_named_handler_short_stays_on_one_line() {
    assert_eq!(
        fmt80("f x = do_thing x with console"),
        "f x = do_thing x with console\n"
    );
}

#[test]
fn with_named_handler_long_stays_attached_to_expression() {
    let src = "f x = some_very_long_function_call x y z with some_long_handler_name";
    let result = fmt(src, 50);
    assert!(
        result.contains("z with some_long_handler_name"),
        "with should stay on the expression line: {}",
        result
    );
    assert!(
        !result.contains("\n  with some_long_handler_name"),
        "with must not break away from its expression: {}",
        result
    );
    assert_eq!(
        try_parse_normalized(src),
        try_parse_normalized(&result),
        "formatted named with should preserve the AST"
    );
}

#[test]
fn with_inline_handler_braces_on_same_line() {
    let src = "f x = do_thing x with {\n  log msg = { println msg; resume () },\n}";
    let result = fmt80(src);
    assert!(result.contains("with {"), "result: {}", result);
}

#[test]
fn with_nested_preserves_parens() {
    let src = "f x = (g x with h1) with {\n  fail _ = 1\n}";
    let result = fmt80(src);
    assert!(
        result.contains("(g x with h1) with"),
        "nested with must keep parens: {}",
        result
    );
}

// --- Lambda ---

#[test]
fn lambda_short_stays_on_one_line() {
    assert_eq!(fmt80("f x = fun y -> y + 1"), "f x = fun y -> y + 1\n");
}

#[test]
fn lambda_long_breaks_after_arrow() {
    let src = "f x = fun some_long_param -> some_very_long_expression some_long_param other_arg";
    let result = fmt(src, 50);
    assert!(result.contains(" ->\n"), "result: {}", result);
}

// --- Imports ---

#[test]
fn import_simple() {
    assert_eq!(fmt80("import Std.List"), "import Std.List\n");
}

#[test]
fn import_redundant_alias_is_removed() {
    assert_eq!(fmt80("import Foo.Bar as Bar"), "import Foo.Bar\n");
}

#[test]
fn import_redundant_alias_with_exposing_is_removed() {
    assert_eq!(
        fmt80("import Foo.Bar as Bar (baz)"),
        "import Foo.Bar (baz)\n"
    );
}

#[test]
fn import_non_redundant_alias_is_kept() {
    assert_eq!(fmt80("import Foo.Bar as B"), "import Foo.Bar as B\n");
}

#[test]
fn import_exposing_short() {
    assert_eq!(
        fmt80("import Std.Test (describe, test)"),
        "import Std.Test (describe, test)\n"
    );
}

#[test]
fn import_exposing_long_breaks() {
    let src = "import Some.Very.Long.Module (first_thing, second_thing, third_thing, fourth_thing)";
    let result = fmt(src, 50);
    assert!(result.contains("\n"), "should break: {}", result);
    assert!(result.contains("first_thing"), "result: {}", result);
}

// --- Import sorting ---

#[test]
fn imports_sorted_std_first() {
    let src = "import MyModule\nimport Std.List\nimport Std.Array\nimport Another";
    let result = fmt80(src);
    let lines: Vec<&str> = result.lines().collect();
    assert_eq!(lines[0], "import Std.Array");
    assert_eq!(lines[1], "import Std.List");
    assert_eq!(lines[2], "import Another");
    assert_eq!(lines[3], "import MyModule");
}

#[test]
fn imports_already_sorted_unchanged() {
    let src = "import Std.List\nimport Std.Test (describe, test)\nimport MyModule";
    let result = fmt80(src);
    assert!(
        result.starts_with("import Std.List\nimport Std.Test"),
        "result: {}",
        result
    );
}

// --- Blank line normalization ---

#[test]
fn multiple_blank_lines_collapsed_to_one() {
    let src = "x () = 1\n\n\n\n\ny () = 2";
    assert_eq!(fmt80(src), "x () = 1\n\ny () = 2\n");
}

#[test]
fn single_blank_line_preserved() {
    let src = "x () = 1\n\ny () = 2";
    assert_eq!(fmt80(src), "x () = 1\n\ny () = 2\n");
}

// --- Triple-quoted / multiline strings ---

#[test]
fn multiline_string_preserved() {
    let src = "x () = \"\"\"\n  hello\n  world\n  \"\"\"";
    let result = fmt80(src);
    assert!(
        result.contains("\"\"\""),
        "should contain triple quotes: {}",
        result
    );
    assert!(
        result.contains("hello"),
        "should contain content: {}",
        result
    );
    assert!(
        result.contains("world"),
        "should contain content: {}",
        result
    );
    // Idempotent
    let second = fmt80(&result);
    assert_eq!(result, second, "multiline string not idempotent");
}

#[test]
fn multiline_string_in_function() {
    let src = "main () = {\n  let poem = \"\"\"\n    Roses are red,\n    Violets are blue,\n    \"\"\"\n  poem\n}";
    let result = fmt80(src);
    assert!(
        result.contains("\"\"\""),
        "should preserve triple quotes: {}",
        result
    );
    assert!(
        result.contains("Roses are red,"),
        "should preserve content: {}",
        result
    );
    let second = fmt80(&result);
    assert_eq!(
        result, second,
        "multiline string in function not idempotent"
    );
}

#[test]
fn raw_string_preserved() {
    let src = "path () = @\"C:\\Users\\dylan\"";
    let result = fmt80(src);
    assert!(
        result.contains("@\""),
        "should contain raw string prefix: {}",
        result
    );
    assert!(
        result.contains("C:\\Users\\dylan"),
        "should preserve backslashes: {}",
        result
    );
    let second = fmt80(&result);
    assert_eq!(result, second, "raw string not idempotent");
}

#[test]
fn raw_multiline_string_preserved() {
    let src = "x () = @\"\"\"\n  \\d+\n  \\s*\n  \"\"\"";
    let result = fmt80(src);
    assert!(
        result.contains("@\"\"\""),
        "should contain raw triple quotes: {}",
        result
    );
    assert!(
        result.contains("\\d+"),
        "should preserve raw content: {}",
        result
    );
    let second = fmt80(&result);
    assert_eq!(result, second, "raw multiline string not idempotent");
}

#[test]
fn interpolated_string_preserved() {
    let src = "x () = $\"hello {name}\"";
    let result = fmt80(src);
    assert!(
        result.contains("$\""),
        "should contain interp prefix: {}",
        result
    );
    assert!(result.contains("{name}"), "should contain hole: {}", result);
    let second = fmt80(&result);
    assert_eq!(result, second, "interpolated string not idempotent");
}

#[test]
fn interpolated_multiline_string_preserved() {
    let src = "x () = $\"\"\"\n  x = {show x}\n  y = {show y}\n  \"\"\"";
    let result = fmt80(src);
    assert!(
        result.contains("$\"\"\""),
        "should contain interp triple quotes: {}",
        result
    );
    assert!(
        result.contains("{show x}"),
        "should contain hole: {}",
        result
    );
    let second = fmt80(&result);
    assert_eq!(
        result, second,
        "interpolated multiline string not idempotent"
    );
}

#[test]
fn interpolated_string_expr_stays_flat_at_narrow_width() {
    // Even at narrow width, expressions inside interp holes must not break
    // (breaking would insert a literal newline in the string)
    let src = "x () = $\"result: {some_long_function arg1 arg2}\"";
    let result = fmt(src, 20);
    assert!(
        result.contains("{some_long_function arg1 arg2}"),
        "interp hole expr should not break: {}",
        result
    );
}

#[test]
fn interpolated_string_binop_stays_flat() {
    let src = "x () = $\"sum: {a + b + c}\"";
    let result = fmt(src, 20);
    assert!(
        result.contains("{a + b + c}"),
        "binop in interp hole should not break: {}",
        result
    );
}

#[test]
fn interpolated_multiline_expr_stays_flat() {
    let src = "x () = $\"\"\"\n  value: {some_function arg1 arg2}\n  \"\"\"";
    let result = fmt(src, 20);
    assert!(
        result.contains("{some_function arg1 arg2}"),
        "interp hole in multiline should not break: {}",
        result
    );
}

#[test]
fn escaped_quote_in_string_preserved() {
    let src = "x () = \"hello \\\"world\\\"\"";
    let result = fmt80(src);
    assert!(result.contains("\\\""), "should escape quotes: {}", result);
    // Must not produce triple-quote """
    assert!(
        !result.contains("\"\"\""),
        "should not produce triple quotes: {}",
        result
    );
    let second = fmt80(&result);
    assert_eq!(result, second, "escaped quotes not idempotent");
}

// --- Tuple types ---

#[test]
fn tuple_type_round_trips() {
    assert_eq!(
        fmt80("fun swap : (a, b) -> (b, a)"),
        "fun swap : (a, b) -> (b, a)\n"
    );
}

#[test]
fn tuple_type_as_app_arg_not_double_parened() {
    assert_eq!(
        fmt80("fun foo : List (a, b) -> Int"),
        "fun foo : List (a, b) -> Int\n"
    );
}

// --- Function types as parameters ---

#[test]
fn fun_sig_arrow_param_gets_parens() {
    assert_eq!(
        fmt80("fun apply : (a -> b) -> a -> b"),
        "fun apply : (a -> b) -> a -> b\n"
    );
}

#[test]
fn fun_sig_multiple_arrow_params_get_parens() {
    assert_eq!(
        fmt80("fun compose : (b -> c) -> (a -> b) -> a -> c"),
        "fun compose : (b -> c) -> (a -> b) -> a -> c\n"
    );
}

#[test]
fn fun_sig_arrow_return_type_no_parens() {
    // Return type is right-associative, no parens needed
    assert_eq!(
        fmt80("fun curry : a -> b -> c"),
        "fun curry : a -> b -> c\n"
    );
}

#[test]
fn fun_sig_arrow_return_type_with_effects_gets_parens() {
    // Return type arrow with `needs` must be parenthesized to preserve scoping
    assert_eq!(
        fmt80("fun some_fun : String -> (Unit -> Unit needs {Stdio})"),
        "fun some_fun : String -> (Unit -> Unit needs {Stdio})\n"
    );
}

#[test]
fn type_app_arrow_arg_gets_parens() {
    // Arrow inside a type application needs parens: `List (a -> b)` not `List a -> b`
    assert_eq!(
        fmt80("fun run_all : List (Unit -> Unit needs {Reg}) -> Int"),
        "fun run_all : List (Unit -> Unit needs {Reg}) -> Int\n"
    );
    // Also without effects
    assert_eq!(
        fmt80("fun foo : List (a -> b) -> Int"),
        "fun foo : List (a -> b) -> Int\n"
    );
}

#[test]
fn effect_op_arrow_param_gets_parens() {
    let src = "effect Scope {\n  fun acquire_scoped : (Unit -> a) -> (a -> Unit) -> a\n}";
    let result = fmt80(src);
    assert!(
        result.contains("(Unit -> a) -> (a -> Unit) -> a"),
        "arrow params should be parenthesized: {}",
        result
    );
}

#[test]
fn trait_method_arrow_param_gets_parens() {
    let src = "trait Functor a {\n  fun map : (b -> c) -> a b -> a c\n}";
    let result = fmt80(src);
    assert!(
        result.contains("(b -> c) -> a b -> a c"),
        "arrow param should be parenthesized: {}",
        result
    );
}

#[test]
fn trait_default_method_body_preserved() {
    let src = "trait ToJson a {\n  fun to_json_with : a -> b -> c\n  fun to_json : a -> b\n  to_json x = to_json_with default_options x\n}";
    let result = fmt80(src);
    assert!(
        result.contains("to_json x = to_json_with default_options x"),
        "default body should be preserved: {}",
        result
    );
}

#[test]
fn empty_trait_body_stays_inline() {
    assert_eq!(fmt80("trait PgType a {\n}"), "trait PgType a {}\n");
}

#[test]
fn empty_impl_body_stays_inline() {
    assert_eq!(
        fmt80("impl PgType for Int {\n}"),
        "impl PgType for Int {}\n"
    );
}

#[test]
fn impl_parenthesized_trait_type_arg_round_trips() {
    assert_eq!(
        fmt80(
            "impl Selectable (Selected2 a b) for Select2 a b {\n  to_projection selection = selection\n}"
        ),
        "impl Selectable (Selected2 a b) for Select2 a b {\n  to_projection selection = selection\n}\n"
    );
}

#[test]
fn impl_for_target_with_concrete_arg_keeps_parens() {
    // `Db.Required` is a concrete type argument, so the parens around the
    // `for` target are required to round-trip and must be preserved.
    assert_eq!(
        fmt80("impl Selectable User for (Users source Db.Required) {\n  to_projection u = u\n}"),
        "impl Selectable User for (Users source Db.Required) {\n  to_projection u = u\n}\n"
    );
}

#[test]
fn impl_structured_tuple_target_round_trips() {
    assert_eq!(
        fmt80(
            "impl Selectable (a, b) for (Column sa na a, Column sb nb b) where {a: PgType, b: PgType} {\n  to_projection pair = pair\n}"
        ),
        "impl Selectable (a, b) for (Column sa na a, Column sb nb b) where {a: PgType, b: PgType} {\n  to_projection pair = pair\n}\n"
    );
}

#[test]
fn impl_where_app_round_trips() {
    assert_eq!(
        fmt80(
            "impl Selectable (Labeled n out) for (Labeled n field)\n  where {Selectable field out}\n{\n  to_row selection = selection\n}"
        ),
        "impl Selectable (Labeled n out) for Labeled n field\n  where {Selectable field out}\n{\n  to_row selection = selection\n}\n"
    );
}

#[test]
fn impl_mixed_where_bounds_and_apps_round_trips() {
    assert_eq!(
        fmt80(
            "impl Selectable (Record out) for (Record fields) where {fields: HasLabel, Selectable fields out} {\n  to_row selection = selection\n}"
        ),
        "impl Selectable (Record out) for Record fields\n  where {fields: HasLabel, Selectable fields out}\n{\n  to_row selection = selection\n}\n"
    );
}

#[test]
fn fun_sig_nested_arrow_param_gets_parens() {
    assert_eq!(
        fmt80("fun foo : ((a -> b) -> c) -> c"),
        "fun foo : ((a -> b) -> c) -> c\n"
    );
}

// --- Trailing lambda ---

#[test]
fn trailing_lambda_with_block_body() {
    let src = "f x = try (fun () -> {\n  let y = 1\n  y\n})";
    let result = fmt80(src);
    assert!(result.contains("try (fun () -> {"), "result: {}", result);
    assert!(result.contains("})"), "result: {}", result);
}

/// A list literal before a trailing lambda should stay on one line even when
/// the lambda body is wide enough to force its own multi-line layout. The
/// list's group otherwise gets broken because fit-measurement walks past the
/// group into the lambda body's flat form.
#[test]
fn trailing_lambda_keeps_before_args_flat() {
    let src = "\
f x = execute sql [text \"Alice\"] (fun () -> User {
  id: column_uuid,
  name: column_string,
  age: column_int,
  created_at: column_naive_datetime,
})";
    let result = fmt80(src);
    assert!(
        result.contains("execute sql [text \"Alice\"] (fun () -> User {"),
        "list should stay inline: {}",
        result
    );
}

/// A small record body in a trailing lambda should still be allowed to stay
/// flat — we do not unconditionally break record bodies.
#[test]
fn trailing_lambda_small_record_body_stays_flat() {
    let src = "f x = g [x] (fun () -> User { name: \"foo\", age: 1 })";
    let result = fmt80(src);
    assert!(
        result.contains("User { name: \"foo\", age: 1 }"),
        "small record should stay flat: {}",
        result
    );
}

// --- Handler arms ---

#[test]
fn handler_arm_zero_arg_gets_unit() {
    let src = "f x = compute () with {\n  get () = resume 0\n  put v = resume ()\n}";
    let result = fmt80(src);
    assert!(
        result.contains("get () ="),
        "should preserve (): {}",
        result
    );
}

#[test]
fn named_handler_def_zero_arg_gets_unit() {
    let src = "handler my_state for State {\n  get () = resume 42\n  put v = resume ()\n}";
    let result = fmt80(src);
    assert!(
        result.contains("get () ="),
        "named handler should preserve () for zero-arg ops: {}",
        result
    );
}

#[test]
fn inline_handler_named_then_inline_no_comma_before_inline() {
    let src = "f x = compute () with {\n  console,\n  fail msg = Err msg\n}";
    let result = fmt80(src);
    // Named handler always gets trailing comma
    assert!(
        result.contains("console,\n"),
        "named handler should have trailing comma: {}",
        result
    );
    assert!(
        !result.contains("Err msg,"),
        "no comma after inline arm: {}",
        result
    );
}

#[test]
fn inline_handler_only_named_gets_commas() {
    let src = "f x = compute () with {\n  console,\n  to_result,\n}";
    let result = fmt80(src);
    // Named-only handlers go on one line: `{ console, to_result }`
    assert!(
        result.contains("{console, to_result}"),
        "result: {}",
        result
    );
}

#[test]
fn inline_handler_named_with_comments_preserves_multiline() {
    let src =
        "main () = {\n  f () with {\n    console_log,\n    console_log2,\n    # a comment\n  }\n}";
    let result = fmt80(src);
    // Comments inside the handler block must be preserved; block must NOT collapse
    assert!(
        result.contains("# a comment"),
        "comment was dropped: {}",
        result
    );
    assert!(
        result.contains("console_log,\n"),
        "must stay multiline: {}",
        result
    );
}

// --- Comments ---

#[test]
fn comment_indentation_preserved() {
    let src = "#   indented comment\nx () = 1";
    let result = fmt80(src);
    assert!(
        result.contains("#   indented comment"),
        "should preserve indent: {}",
        result
    );
}

// --- With on block-like ---

#[test]
fn with_named_on_block_stays_on_closing_brace_line() {
    let src = "f x = {\n  compute ()\n} with handler_name";
    let result = fmt80(src);
    assert!(result.contains("} with handler_name"), "result: {}", result);
}

// --- Ascription ---

#[test]
fn ascription_not_double_parened() {
    let src = "f x = show (from_enum 1 : Color)";
    let result = fmt80(src);
    assert!(!result.contains("(("), "should not double-wrap: {}", result);
}

// --- Application ---

#[test]
fn app_breaks_across_lines_when_too_narrow() {
    let src = "f x = some_function arg1 arg2 arg3";
    let result = fmt(src, 20);
    assert!(
        result.contains("some_function\n    arg1\n    arg2\n    arg3"),
        "app should break one argument per line: {}",
        result
    );
}

#[test]
fn compound_func_gets_parens() {
    let src = "f x = (resume y) z";
    let result = fmt80(src);
    assert!(result.contains("(resume y) z"), "result: {}", result);
}

// --- Binary operators ---

#[test]
fn binop_chain_stays_on_eq_line() {
    let src = "f x = \"hello\" <> \" \" <> \"world\"";
    assert_eq!(fmt80(src), "f x = \"hello\" <> \" \" <> \"world\"\n");
}

#[test]
fn binop_chain_breaks_before_operator_indented() {
    let src = "f x = some_long_name + another_long_name + yet_another_long_name";
    let result = fmt(src, 40);
    assert!(
        result.contains("f x = some_long_name\n"),
        "first operand on = line: {}",
        result
    );
    assert!(
        result.contains("  + another_long_name\n"),
        "indented continuation: {}",
        result
    );
}

#[test]
fn binop_chain_preserves_comments() {
    let src = "f x = \"{\"\n  # join pairs\n  <> join \", \" pairs\n  # close\n  <> \"}\"";
    let result = fmt80(src);
    assert!(
        result.contains("# join pairs"),
        "should preserve comment: {}",
        result
    );
    assert!(
        result.contains("# close"),
        "should preserve comment: {}",
        result
    );
    assert!(
        result.contains("<> join"),
        "should have operator: {}",
        result
    );
}

#[test]
fn binop_chain_multiline_preserved() {
    // User explicitly put operators on new lines - should stay multi-line
    let src = "f x = a\n  + b\n  + c";
    let result = fmt80(src);
    assert!(
        result.contains("\n  + b"),
        "should stay multiline: {}",
        result
    );
    assert!(
        result.contains("\n  + c"),
        "should stay multiline: {}",
        result
    );
}

// --- List comprehensions ---

#[test]
fn list_comprehension_simple() {
    assert_eq!(fmt80("f x = [y * 2 | y <- x]"), "f x = [y * 2 | y <- x]\n");
}

#[test]
fn list_comprehension_with_guard() {
    assert_eq!(
        fmt80("f x = [y | y <- x, y > 0]"),
        "f x = [y | y <- x, y > 0]\n"
    );
}

#[test]
fn list_comprehension_multiple_generators() {
    assert_eq!(
        fmt80("f x = [(a, b) | a <- x, b <- x, a > b]"),
        "f x = [(a, b) | a <- x, b <- x, a > b]\n"
    );
}

#[test]
fn list_comprehension_with_let() {
    assert_eq!(
        fmt80("f x = [y * 2 | y <- x, let z = y + 1, z > 3]"),
        "f x = [y * 2 | y <- x, let z = y + 1, z > 3]\n"
    );
}

// --- Round-trip: stdlib .saga files format cleanly, idempotently, and preserve AST ---

fn collect_dy_files() -> Vec<std::path::PathBuf> {
    let mut files = Vec::new();
    for dir in &["src/stdlib"] {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().is_some_and(|e| e == "saga") {
                    files.push(path);
                }
            }
        }
    }
    files.sort();
    files
}

#[test]
fn round_trip_all_dy_files() {
    let mut failures = Vec::new();

    for path in collect_dy_files() {
        let source = std::fs::read_to_string(&path).unwrap();
        let name = path.display().to_string();

        // 1. Format (skip files that don't parse)
        let first = match try_fmt(&source, 80) {
            Some(f) => f,
            None => continue,
        };

        // 2. Idempotency: format again, should be identical
        let second = match try_fmt(&first, 80) {
            Some(f) => f,
            None => {
                failures.push(format!("{}: re-format failed", name));
                continue;
            }
        };
        if first != second {
            failures.push(format!("{}: not idempotent", name));
        }

        // 3. Round-trip: normalized AST should be unchanged after formatting
        let original_ast = match try_parse_normalized(&source) {
            Some(a) => a,
            None => continue,
        };
        let formatted_ast = match try_parse_normalized(&first) {
            Some(a) => a,
            None => {
                failures.push(format!("{}: re-parse failed", name));
                continue;
            }
        };
        if original_ast != formatted_ast {
            failures.push(format!("{}: AST changed", name));
        }
    }

    assert!(
        failures.is_empty(),
        "Round-trip failures:\n{}",
        failures.join("\n")
    );
}

#[test]
fn formats_neweffect_declaration() {
    assert_eq!(
        fmt("pub neweffect UserRepo=Repo UserDb", 80),
        "pub neweffect UserRepo = Repo UserDb\n"
    );
}
