use std::collections::HashMap;

use super::rename_vars;
use crate::token::Span;

// --- Type representation ---

/// A single entry in an effect row.
#[derive(Debug, Clone, PartialEq)]
pub struct EffectEntry {
    /// Canonical effect name: `State`, `Std.Log.Log`, etc.
    pub name: String,
    /// Type arguments: `[Int]` in `State Int`
    pub args: Vec<Type>,
}

impl EffectEntry {
    pub fn unnamed(name: String, args: Vec<Type>) -> Self {
        EffectEntry { name, args }
    }

    /// Two entries are in the same effect family if they share a canonical name.
    pub fn matches(&self, other: &EffectEntry) -> bool {
        self.name == other.name
    }

    pub fn same_instantiation(&self, other: &EffectEntry) -> bool {
        self.name == other.name && self.args == other.args
    }
}

/// An effect row: a list of known effects plus zero or more row variables
/// (tails). The row denotes the *union* of its named effects and all of its
/// tail variables.
///
/// When `tails` is empty, the row is closed (no additional effects allowed).
/// When `tails` is non-empty, the row is open: each tail variable independently
/// stands for a set of additional effects. A row with several tails
/// (`needs {..a, ..b}`) forwards the union of multiple independent open rows;
/// each binds independently during unification.
#[derive(Debug, Clone, PartialEq)]
pub struct EffectRow {
    pub effects: Vec<EffectEntry>,
    pub tails: Vec<Type>,
}

impl EffectRow {
    pub fn closed(effects: Vec<EffectEntry>) -> Self {
        EffectRow {
            effects,
            tails: vec![],
        }
    }

    /// Empty closed row (pure -- no effects).
    pub fn empty() -> Self {
        EffectRow {
            effects: vec![],
            tails: vec![],
        }
    }

    /// True if this is a closed row with no effects.
    pub fn is_empty(&self) -> bool {
        self.effects.is_empty() && self.tails.is_empty()
    }

    /// True if the row has at least one open tail.
    pub fn is_open(&self) -> bool {
        !self.tails.is_empty()
    }

    /// The variable IDs of all tails that are bare type variables, in order.
    pub fn tail_var_ids(&self) -> Vec<u32> {
        self.tails
            .iter()
            .filter_map(|t| match t {
                Type::Var(id) => Some(*id),
                _ => None,
            })
            .collect()
    }

    /// Remove handled effects by family name.
    pub fn subtract(&self, handled: &std::collections::HashSet<String>) -> EffectRow {
        let effects = self
            .effects
            .iter()
            .filter(|e| !handled.contains(&e.name))
            .cloned()
            .collect();
        EffectRow {
            effects,
            tails: self.tails.clone(),
        }
    }

    /// Remove handled effects. An effect is identified by its family, so a
    /// handler for `Fail e` removes the row's one `Fail` entry whatever its
    /// arguments (the caller has already unified them).
    pub fn subtract_entries(&self, handled: &[EffectEntry]) -> EffectRow {
        let effects = self
            .effects
            .iter()
            .filter(|entry| !handled.iter().any(|h| h.matches(entry)))
            .cloned()
            .collect();
        EffectRow {
            effects,
            tails: self.tails.clone(),
        }
    }
}

/// Internal type representation used during inference.
/// Separate from ast::TypeExpr, which is surface syntax.
/// All types (including primitives like Int, Bool) are represented as `Con`.
#[derive(Debug, Clone, PartialEq)]
pub enum Type {
    /// Unification variable, solved during inference
    Var(u32),
    /// Function type: a -> b with effect row.
    /// Every function carries an effect row. Pure functions have an empty closed row.
    /// Effectful functions have their effects listed, optionally with an open tail.
    Fun(Box<Type>, Box<Type>, EffectRow),
    /// Named type constructor with args: Int = Con("Int", []), List a = Con("List", [a])
    Con(std::string::String, Vec<Type>),
    /// Anonymous record type: `{ street: String, city: String }`
    /// Fields are sorted by name for canonical comparison.
    Record(Vec<(std::string::String, Type)>),
    /// Error recovery type: unifies with everything, suppresses cascading errors.
    Error,
}

/// Information stored about a registered `type alias`. The body is the
/// fully-converted `Type` produced from the alias's RHS using the alias's
/// parameter variables as positional placeholders. At each use site,
/// `convert_type_expr` substitutes the parameter variables with the
/// provided argument types and yields a fresh `Type` with the alias erased.
#[derive(Debug, Clone)]
pub struct TypeAliasInfo {
    /// Positional parameter variable IDs (matching the order of `type_params`).
    pub param_vars: Vec<u32>,
    /// Pre-converted RHS, expressed in terms of `param_vars`.
    pub body: Type,
    /// Source span of the alias declaration.
    pub span: crate::token::Span,
}

/// Maps bare builtin type names to their canonical (module-qualified) forms.
/// This is the single source of truth for which module each builtin type belongs to.
pub const BUILTIN_TYPE_CANONICAL: &[(&str, &str)] = &[
    ("Int", "Std.Int.Int"),
    ("Float", "Std.Float.Float"),
    ("String", "Std.String.String"),
    ("Bool", "Std.Bool.Bool"),
    ("Unit", "Std.Base.Unit"),
    ("List", "Std.List.List"),
    ("Dict", "Std.Dict.Dict"),
    ("Set", "Std.Set.Set"),
    ("BitString", "Std.BitString.BitString"),
    ("Tuple", "Std.Base.Tuple"),
    ("Handler", "Std.Base.Handler"),
    // Types defined in stdlib .saga files but referenced in the typechecker
    ("Maybe", "Std.Maybe.Maybe"),
    ("Result", "Std.Result.Result"),
    ("Ordering", "Std.Base.Ordering"),
    ("Pid", "Std.Actor.Pid"),
    ("ExitReason", "Std.Actor.ExitReason"),
];

/// Maps bare builtin constructor names to their canonical forms.
pub const BUILTIN_CONSTRUCTOR_CANONICAL: &[(&str, &str)] = &[
    ("Nil", "Std.List.Nil"),
    ("Cons", "Std.List.Cons"),
    ("True", "Std.Bool.True"),
    ("False", "Std.Bool.False"),
    ("Just", "Std.Maybe.Just"),
    ("Nothing", "Std.Maybe.Nothing"),
    ("Ok", "Std.Result.Ok"),
    ("Err", "Std.Result.Err"),
    ("Lt", "Std.Base.Lt"),
    ("Eq", "Std.Base.Eq"),
    ("Gt", "Std.Base.Gt"),
    ("Normal", "Std.Actor.Normal"),
    ("Shutdown", "Std.Actor.Shutdown"),
    ("Killed", "Std.Actor.Killed"),
    ("Noproc", "Std.Actor.Noproc"),
    ("Error", "Std.Actor.Error"),
    ("Other", "Std.Actor.Other"),
];

/// Resolve a bare builtin type name to its canonical form.
/// Returns the input unchanged if it's not a known builtin.
pub fn canonicalize_type_name(name: &str) -> &str {
    BUILTIN_TYPE_CANONICAL
        .iter()
        .find(|(bare, _)| *bare == name)
        .map(|(_, canonical)| *canonical)
        .unwrap_or(name)
}

/// Resolve a bare builtin constructor name to its canonical form.
/// Returns the input unchanged if it's not a known builtin constructor.
pub fn canonicalize_constructor_name(name: &str) -> &str {
    BUILTIN_CONSTRUCTOR_CANONICAL
        .iter()
        .find(|(bare, _)| *bare == name)
        .map(|(_, canonical)| *canonical)
        .unwrap_or(name)
}

/// Check if a name is the canonical form of a known builtin type.
/// Catches names like `"Std.Base.Tuple"` that were canonicalized by the
/// resolve pass but aren't registered in type_arity (variadic types).
pub fn is_builtin_canonical(name: &str) -> bool {
    BUILTIN_TYPE_CANONICAL
        .iter()
        .any(|(_, canonical)| *canonical == name)
}

/// Get the bare (user-facing) name from a canonical type name.
/// `"Std.Int.Int"` → `"Int"`, `"MyMod.Foo"` → `"Foo"`, `"Handler"` → `"Handler"`.
pub fn bare_type_name(canonical: &str) -> &str {
    canonical.rsplit('.').next().unwrap_or(canonical)
}

/// Mangle a canonical type name for use in Erlang identifiers (e.g. dict names).
/// Replaces dots with underscores: `"Std.Int.Int"` → `"Std_Int_Int"`.
pub fn mangle_type_name(canonical: &str) -> String {
    canonical.replace('.', "_")
}

/// Tuples are variable-arity: `(a, b)` and `(a, b, c)` are distinct concrete
/// types but share the canonical name `"Std.Base.Tuple"`. For impl keying and
/// dict naming we need to distinguish them, so suffix the canonical name with
/// the arity for tuple targets. Non-tuple names pass through unchanged.
pub fn arity_keyed_target_name(canonical: &str, arity: usize) -> String {
    if canonical == canonicalize_type_name("Tuple") {
        format!("{}.{}", canonical, arity)
    } else {
        canonical.to_string()
    }
}

/// Build a dict constructor name from canonical trait name, type args, erlang module, and target type.
/// Both `elaborate.rs` and `check_module.rs` must produce identical names for the same impl.
pub fn make_dict_name(
    canonical_trait: &str,
    trait_type_args: &[String],
    erlang_module: &str,
    target_type: &str,
) -> String {
    let mangled_trait = mangle_type_name(canonical_trait);
    let type_args_suffix = if trait_type_args.is_empty() {
        String::new()
    } else {
        format!("_{}", trait_type_args.join("_"))
    };
    let mangled_type = mangle_type_name(target_type);
    if erlang_module.is_empty() {
        format!(
            "__dict_{}{}_{}",
            mangled_trait, type_args_suffix, mangled_type
        )
    } else {
        format!(
            "__dict_{}{}_{}_{}",
            mangled_trait, type_args_suffix, erlang_module, mangled_type
        )
    }
}

/// Convenience constructors for built-in types
impl Type {
    /// Pure function type: a -> b with empty closed effect row.
    pub fn arrow(a: Type, b: Type) -> Type {
        Type::Fun(Box::new(a), Box::new(b), EffectRow::closed(vec![]))
    }
    pub fn con(name: &str) -> Type {
        Type::Con(canonicalize_type_name(name).into(), vec![])
    }
    pub fn int() -> Type {
        Type::con(canonicalize_type_name("Int"))
    }
    pub fn float() -> Type {
        Type::con(canonicalize_type_name("Float"))
    }
    pub fn string() -> Type {
        Type::con(canonicalize_type_name("String"))
    }
    pub fn bool() -> Type {
        Type::con(canonicalize_type_name("Bool"))
    }
    pub fn unit() -> Type {
        Type::con(canonicalize_type_name("Unit"))
    }

    /// The type of a handler value for `effects` whose arms perform `needs`
    /// where it is installed (`Handler Log needs {IO}`). The row is carried
    /// as the last argument, a `Unit -> Unit` arrow with that row, so that it
    /// is substituted, unified and generalized like any other row.
    pub fn handler(mut effects: Vec<Type>, needs: EffectRow) -> Type {
        effects.push(handler_needs_arg(needs));
        Type::Con(canonicalize_type_name("Handler").into(), effects)
    }
}

/// The name of the type constructor that wraps an effect entry's callback
/// row (`Twice {Ask}`). Not a name a program can write.
pub const CALLBACK_ROW_CON: &str = "{callbacks}";

/// The last argument of an entry for an effect declared with a callback row
/// (`effect Twice {..r}`): what the callbacks of its operations perform,
/// where the operation is handled. Carried as a type (a `Unit -> Unit`
/// arrow with that row, under `CALLBACK_ROW_CON`) so that it is substituted,
/// unified and generalized like any other row.
pub fn callback_row_arg(row: EffectRow) -> Type {
    Type::Con(
        CALLBACK_ROW_CON.into(),
        vec![Type::Fun(
            Box::new(Type::unit()),
            Box::new(Type::unit()),
            row,
        )],
    )
}

/// The row a callback-row argument (`callback_row_arg`) carries.
pub fn callback_row_of(arg: &Type) -> Option<&EffectRow> {
    match arg {
        Type::Con(name, args) if name == CALLBACK_ROW_CON => match args.first() {
            Some(Type::Fun(_, _, row)) => Some(row),
            _ => None,
        },
        _ => None,
    }
}

/// The callback row of an effect entry, if its effect declares one.
pub fn entry_callback_row(entry: &EffectEntry) -> Option<&EffectRow> {
    entry.args.last().and_then(callback_row_of)
}

/// The argument of a `Handler` type that carries its `needs` row.
pub fn handler_needs_arg(needs: EffectRow) -> Type {
    Type::Fun(Box::new(Type::unit()), Box::new(Type::unit()), needs)
}

/// Whether `name` is the `Handler` type constructor.
pub fn is_handler_type_name(name: &str) -> bool {
    name == canonicalize_type_name("Handler")
}

/// The `needs` row of a `Handler` type with arguments `args`: its last
/// argument (`Type::handler`). The others are the effects it handles.
pub fn handler_needs_of(args: &[Type]) -> Option<&EffectRow> {
    match args.last() {
        Some(Type::Fun(_, _, row)) => Some(row),
        _ => None,
    }
}

/// The effects a `Handler` type with arguments `args` handles: every
/// argument but the `needs` row.
pub fn handler_effect_args(args: &[Type]) -> &[Type] {
    match args.split_last() {
        Some((Type::Fun(..), effects)) => effects,
        _ => args,
    }
}

fn fmt_row_entries(row: &EffectRow, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "needs ")?;
    fmt_row_braces(row, f)
}

/// `{A, B x, ..r}`: a row's entries and tails in braces.
fn fmt_row_braces(row: &EffectRow, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "{{")?;
    for (i, entry) in row.effects.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{}", entry.name)?;
        for arg in &entry.args {
            fmt_effect_arg(arg, f)?;
        }
    }
    for (i, tail) in row.tails.iter().enumerate() {
        if !row.effects.is_empty() || i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "..{}", tail)?;
    }
    write!(f, "}}")
}

/// One argument of an effect application, with its leading space. A
/// callback row is shown in braces (`Twice {Ask}`), and not at all when it
/// is empty (`Twice`).
fn fmt_effect_arg(arg: &Type, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match callback_row_of(arg) {
        Some(row) if row.is_empty() => Ok(()),
        Some(row) => {
            write!(f, " ")?;
            fmt_row_braces(row, f)
        }
        None => match arg {
            Type::Con(n, inner_args) if !inner_args.is_empty() && bare_type_name(n) != "Tuple" => {
                write!(f, " ({})", arg)
            }
            _ => write!(f, " {}", arg),
        },
    }
}

impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Type::Var(id) => write!(f, "?{}", id),
            Type::Fun(a, b, row) => {
                match a.as_ref() {
                    Type::Fun(_, _, _) => write!(f, "({}) -> {}", a, b)?,
                    _ => write!(f, "{} -> {}", a, b)?,
                }
                if !row.effects.is_empty() || !row.tails.is_empty() {
                    write!(f, " ")?;
                    fmt_row_entries(row, f)?;
                }
                Ok(())
            }
            Type::Con(name, _) if name == CALLBACK_ROW_CON => match callback_row_of(self) {
                Some(row) => fmt_row_braces(row, f),
                None => write!(f, "{{}}"),
            },
            Type::Con(name, args) if is_handler_type_name(name) => {
                write!(f, "Handler")?;
                for arg in handler_effect_args(args) {
                    match arg {
                        Type::Con(n, inner_args)
                            if !inner_args.is_empty() && bare_type_name(n) != "Tuple" =>
                        {
                            write!(f, " ({})", arg)?;
                        }
                        _ => write!(f, " {}", arg)?,
                    }
                }
                if let Some(row) = handler_needs_of(args)
                    && (!row.effects.is_empty() || !row.tails.is_empty())
                {
                    write!(f, " ")?;
                    fmt_row_entries(row, f)?;
                }
                Ok(())
            }
            Type::Con(name, args) => {
                let display_name = bare_type_name(name);
                let is_tuple = display_name == "Tuple";
                if args.is_empty() {
                    write!(f, "{}", display_name)
                } else if is_tuple && args.len() >= 2 {
                    // Display as (A, B, ...) instead of Tuple A B
                    write!(f, "(")?;
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{}", arg)?;
                    }
                    write!(f, ")")
                } else {
                    write!(f, "{}", display_name)?;
                    for arg in args {
                        // Wrap multi-arg type applications in parens for readability,
                        // but not tuples (they already render as (A, B))
                        fmt_effect_arg(arg, f)?;
                    }
                    Ok(())
                }
            }
            Type::Record(fields) => {
                write!(f, "{{ ")?;
                for (i, (name, ty)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}: {}", name, ty)?;
                }
                write!(f, " }}")
            }
            Type::Error => write!(f, "<error>"),
        }
    }
}

/// Render a type like `Display`, but with type constructors shown under their
/// full canonical (module-qualified) names instead of their bare names. Used to
/// disambiguate error messages when two structurally distinct types collapse to
/// the same bare rendering — e.g. `A.Foo` vs `B.Foo`, both of which `Display` as
/// `Foo`, or the builtin `Std.Dict.Dict` vs a stray same-named constructor.
pub fn render_type_qualified(ty: &Type) -> String {
    fn go(ty: &Type, out: &mut String) {
        match ty {
            Type::Con(name, args) => {
                out.push_str(name);
                for arg in args {
                    out.push(' ');
                    match arg {
                        Type::Con(_, inner) if !inner.is_empty() => {
                            out.push('(');
                            go(arg, out);
                            out.push(')');
                        }
                        _ => go(arg, out),
                    }
                }
            }
            Type::Fun(a, b, _) => {
                match a.as_ref() {
                    Type::Fun(_, _, _) => {
                        out.push('(');
                        go(a, out);
                        out.push(')');
                    }
                    _ => go(a, out),
                }
                out.push_str(" -> ");
                go(b, out);
            }
            // Other shapes don't collide on bare-vs-qualified names; defer to
            // the standard Display so we don't reimplement records/rows/etc.
            other => out.push_str(&other.to_string()),
        }
    }
    let mut out = String::new();
    go(ty, &mut out);
    out
}

// --- Substitution ---

/// Maps type variable IDs to their solved types.
#[derive(Debug, Default, Clone)]
pub struct Substitution {
    map: HashMap<u32, Type>,
    /// Row variable bindings for effect row polymorphism.
    pub(crate) row_map: HashMap<u32, EffectRow>,
    /// Effects each unbound row variable shares a row with. A row holds one
    /// application per effect family, so if `{Fail Int, ..r}` exists anywhere
    /// then `r` may only ever contain `Fail` at `Int`. Checked (and passed on
    /// to the new tail) when the variable is bound; see
    /// `Checker::bind_row_checked`. Kept here so speculative unification that
    /// restores a saved substitution restores these too.
    pub(crate) row_companions: HashMap<u32, Vec<EffectEntry>>,
}

impl Substitution {
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of solved type-variable bindings. Grows monotonically as
    /// inference progresses, so it doubles as a cheap "did the solver make
    /// progress?" signal for the pending-constraint worklist.
    pub fn solved_count(&self) -> usize {
        self.map.len()
    }

    /// Apply the substitution to a type, following chains of variables.
    pub fn apply(&self, ty: &Type) -> Type {
        match ty {
            Type::Var(id) => {
                if let Some(resolved) = self.map.get(id) {
                    self.apply(resolved)
                } else {
                    ty.clone()
                }
            }
            Type::Fun(a, b, row) => Type::Fun(
                Box::new(self.apply(a)),
                Box::new(self.apply(b)),
                self.apply_effect_row(row),
            ),
            Type::Con(name, args) => {
                Type::Con(name.clone(), args.iter().map(|a| self.apply(a)).collect())
            }
            Type::Record(fields) => Type::Record(
                fields
                    .iter()
                    .map(|(name, ty)| (name.clone(), self.apply(ty)))
                    .collect(),
            ),
            Type::Error => Type::Error,
        }
    }

    /// Apply the substitution to an effect row, resolving type args and chasing
    /// row variable bindings.
    pub fn apply_effect_row(&self, row: &EffectRow) -> EffectRow {
        let mut effects: Vec<EffectEntry> = vec![];
        let push_effect = |effects: &mut Vec<EffectEntry>, entry: &EffectEntry| {
            let resolved = EffectEntry {
                name: entry.name.clone(),
                args: entry.args.iter().map(|t| self.apply(t)).collect(),
            };
            if !effects.iter().any(|e| e.same_instantiation(&resolved)) {
                effects.push(resolved);
            }
        };
        for entry in &row.effects {
            push_effect(&mut effects, entry);
        }

        // Chase each tail's row-variable binding independently, accumulating
        // effects and collecting the leftover (still-unbound) tails. Each tail
        // binds independently, so two tails can resolve to disjoint effect sets.
        let mut out_tails: Vec<Type> = vec![];
        let mut seen_tail_ids: std::collections::HashSet<u32> = std::collections::HashSet::new();
        let mut worklist: std::collections::VecDeque<Type> =
            row.tails.iter().map(|t| self.apply(t)).collect();
        while let Some(tail_ty) = worklist.pop_front() {
            match &tail_ty {
                Type::Var(tail_id) => {
                    if let Some(bound) = self.row_map.get(tail_id) {
                        for entry in &bound.effects {
                            push_effect(&mut effects, entry);
                        }
                        for t in &bound.tails {
                            worklist.push_back(self.apply(t));
                        }
                    } else if seen_tail_ids.insert(*tail_id) {
                        out_tails.push(tail_ty);
                    }
                }
                // A non-variable tail can't be chased further; keep it.
                _ => out_tails.push(tail_ty),
            }
        }
        EffectRow {
            effects,
            tails: out_tails,
        }
    }

    /// Resolve a type variable to its binding, without recursively applying
    /// to the whole type structure. Just chases Var -> Var chains.
    pub fn resolve_var<'a>(&'a self, ty: &'a Type) -> &'a Type {
        let mut current = ty;
        while let Type::Var(id) = current {
            if let Some(resolved) = self.map.get(id) {
                current = resolved;
            } else {
                break;
            }
        }
        current
    }

    /// Bind a row variable to an effect row, with occurs check.
    pub(crate) fn bind_row(&mut self, id: u32, row: EffectRow) -> Result<(), Diagnostic> {
        let mentions_self = row
            .tails
            .iter()
            .any(|t| matches!(t, Type::Var(v) if *v == id));
        if mentions_self {
            // Binding a row variable to a row that only mentions itself
            // (e.g. `..e = ..e`) is a no-op.
            let only_self = row.effects.is_empty()
                && row
                    .tails
                    .iter()
                    .all(|t| matches!(t, Type::Var(v) if *v == id));
            if only_self {
                return Ok(());
            }
            return Err(Diagnostic::error(format!(
                "infinite effect row: ?{} occurs in its own binding",
                id
            )));
        }
        // Inside an effect's argument, such as its callback row (`Twice
        // {..r}` with `r` bound to a row naming `Twice {..r}` again).
        if row
            .effects
            .iter()
            .any(|entry| entry.args.iter().any(|arg| self.mentions_row(id, arg)))
        {
            return Err(Diagnostic::error(
                "infinite effect row: the callbacks of an operation perform that operation's \
                 effect again, nested without end. A callback runs where its operation is \
                 handled, so each level needs another handler further out; this happens when a \
                 function's callback to an operation calls the function itself"
                    .to_string(),
            ));
        }
        self.row_map.insert(id, row);
        Ok(())
    }

    /// Whether the row variable `id` occurs in `ty`, following bindings.
    fn mentions_row(&self, id: u32, ty: &Type) -> bool {
        match ty {
            Type::Var(other) => {
                *other == id
                    || self
                        .map
                        .get(other)
                        .is_some_and(|resolved| self.mentions_row(id, resolved))
            }
            Type::Fun(a, b, row) => {
                self.mentions_row(id, a) || self.mentions_row(id, b) || self.row_mentions(id, row)
            }
            Type::Con(_, args) => args.iter().any(|a| self.mentions_row(id, a)),
            Type::Record(fields) => fields.iter().any(|(_, ty)| self.mentions_row(id, ty)),
            Type::Error => false,
        }
    }

    fn row_mentions(&self, id: u32, row: &EffectRow) -> bool {
        row.tails.iter().any(|tail| match tail {
            Type::Var(other) => {
                *other == id
                    || self
                        .row_map
                        .get(other)
                        .is_some_and(|bound| self.row_mentions(id, bound))
            }
            other => self.mentions_row(id, other),
        }) || row
            .effects
            .iter()
            .any(|entry| entry.args.iter().any(|arg| self.mentions_row(id, arg)))
    }

    /// Bind a type variable to a type, with occurs check.
    pub(crate) fn bind(&mut self, id: u32, ty: &Type) -> Result<(), Diagnostic> {
        if let Type::Var(other) = ty
            && *other == id
        {
            return Ok(());
        }

        if self.occurs(id, ty) {
            return Err(Diagnostic::error(format!(
                "infinite type: ?{} occurs in {}",
                id, ty
            )));
        }
        self.map.insert(id, ty.clone());
        Ok(())
    }

    /// Check if a type variable occurs inside a type (prevents infinite types).
    fn occurs(&self, id: u32, ty: &Type) -> bool {
        match ty {
            Type::Var(other) => {
                if *other == id {
                    return true;
                }
                if let Some(resolved) = self.map.get(other) {
                    self.occurs(id, resolved)
                } else {
                    false
                }
            }
            Type::Fun(a, b, row) => {
                self.occurs(id, a)
                    || self.occurs(id, b)
                    || row
                        .effects
                        .iter()
                        .any(|entry| entry.args.iter().any(|t| self.occurs(id, t)))
            }
            Type::Con(_, args) => args.iter().any(|a| self.occurs(id, a)),
            Type::Record(fields) => fields.iter().any(|(_, ty)| self.occurs(id, ty)),
            Type::Error => false,
        }
    }
}

// --- Type scheme (polymorphism) ---

/// A polymorphic type: forall [vars]. constraints => ty
/// e.g. `forall a. Show a => a -> String`
#[derive(Debug, Clone)]
pub struct Scheme {
    pub forall: Vec<u32>,
    /// Trait constraints: (trait_name, self_type_var_id, extra_type_arg_types).
    /// Extra types are empty for single-param traits like Show.
    /// For multi-param traits like `ConvertTo a b`, the extras track `b` as Type::Var.
    /// Concrete type args like `ConvertTo Int` are stored as Type::Con.
    pub constraints: Vec<(String, u32, Vec<Type>)>,
    pub ty: Type,
}

impl Scheme {
    /// Map forall var IDs to readable names (a, b, c, ...)
    fn var_names(&self) -> HashMap<u32, String> {
        self.forall
            .iter()
            .enumerate()
            .map(|(i, &id)| {
                let name = ((b'a' + i as u8) as char).to_string();
                (id, name)
            })
            .collect()
    }

    /// Return the type with forall variables replaced by readable names (a, b, c, ...).
    /// Apply a substitution first to resolve any solved variables.
    pub fn display_type(&self, sub: &Substitution) -> Type {
        let resolved = sub.apply(&self.ty);
        if self.forall.is_empty() {
            return resolved;
        }
        rename_vars(&resolved, &self.var_names())
    }

    /// Format the type with constraints as a string, e.g. "a -> Unit where {a: Show}"
    pub fn display_with_constraints(&self, sub: &Substitution) -> String {
        let ty = self.display_type(sub);
        if self.constraints.is_empty() {
            return format!("{}", ty);
        }
        let names = self.var_names();
        // Group constraints by type variable
        let mut bounds: HashMap<String, Vec<String>> = HashMap::new();
        for (trait_name, var_id, extra_types) in &self.constraints {
            let var_name = names
                .get(var_id)
                .cloned()
                .unwrap_or_else(|| format!("?{}", var_id));
            let trait_display = if extra_types.is_empty() {
                trait_name.clone()
            } else {
                let extra_names: Vec<String> = extra_types
                    .iter()
                    .map(|ty| match ty {
                        Type::Var(id) => {
                            names.get(id).cloned().unwrap_or_else(|| format!("?{}", id))
                        }
                        other => format!("{}", rename_vars(other, &names)),
                    })
                    .collect();
                format!("{} {}", trait_name, extra_names.join(" "))
            };
            bounds.entry(var_name).or_default().push(trait_display);
        }
        let mut parts: Vec<String> = bounds
            .iter()
            .map(|(var, traits)| format!("{}: {}", var, traits.join(" + ")))
            .collect();
        parts.sort();
        format!("{} where {{{}}}", ty, parts.join(", "))
    }
}

// --- Type environment ---

/// Maps variable names to their type schemes.
#[derive(Debug, Clone, Default)]
pub struct TypeEnv {
    bindings: HashMap<std::string::String, Scheme>,
    /// Tracks the definition-site NodeId for each binding (for find-all-references).
    def_ids: HashMap<std::string::String, crate::ast::NodeId>,
}

impl TypeEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, name: std::string::String, scheme: Scheme) {
        self.bindings.insert(name, scheme);
    }

    /// Insert a binding along with its definition-site NodeId.
    pub fn insert_with_def(
        &mut self,
        name: std::string::String,
        scheme: Scheme,
        def_id: crate::ast::NodeId,
    ) {
        self.bindings.insert(name.clone(), scheme);
        self.def_ids.insert(name, def_id);
    }

    pub fn get(&self, name: &str) -> Option<&Scheme> {
        self.bindings.get(name)
    }

    /// Look up the definition-site NodeId for a binding.
    pub fn def_id(&self, name: &str) -> Option<crate::ast::NodeId> {
        self.def_ids.get(name).copied()
    }

    pub fn remove(&mut self, name: &str) {
        self.bindings.remove(name);
        // Note: we intentionally keep def_ids entries. The definition identity
        // persists even when the binding is temporarily removed (e.g., for
        // generalization in build_fun_scheme).
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &Scheme)> {
        self.bindings.iter().map(|(k, v)| (k.as_str(), v))
    }

    /// All (name, def_id) pairs in the environment.
    pub fn all_def_ids(&self) -> impl Iterator<Item = (String, crate::ast::NodeId)> + '_ {
        self.def_ids.iter().map(|(k, v)| (k.clone(), *v))
    }

    /// Free type variables in the environment (used for generalization).
    pub(crate) fn free_vars(&self, sub: &Substitution) -> Vec<u32> {
        let mut vars = Vec::new();
        for scheme in self.bindings.values() {
            free_vars_in_type(&sub.apply(&scheme.ty), &scheme.forall, &mut vars);
        }
        vars
    }
}

fn free_vars_in_type(ty: &Type, bound: &[u32], out: &mut Vec<u32>) {
    match ty {
        Type::Var(id) => {
            if !bound.contains(id) && !out.contains(id) {
                out.push(*id);
            }
        }
        Type::Fun(a, b, row) => {
            free_vars_in_type(a, bound, out);
            free_vars_in_type(b, bound, out);
            for entry in &row.effects {
                for t in &entry.args {
                    free_vars_in_type(t, bound, out);
                }
            }
            for tail in &row.tails {
                free_vars_in_type(tail, bound, out);
            }
        }
        Type::Con(_, args) => {
            for arg in args {
                free_vars_in_type(arg, bound, out);
            }
        }
        Type::Record(fields) => {
            for (_, ty) in fields {
                free_vars_in_type(ty, bound, out);
            }
        }
        Type::Error => {}
    }
}

// --- Errors ---

#[derive(Debug, Clone)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub severity: Severity,
    pub message: std::string::String,
    pub span: Option<Span>,
    /// For an error in an imported module: where it is in that module. The
    /// diagnostic's own `span` is then the `import` that loaded the module,
    /// in the file being checked.
    pub origin: Option<Box<DiagnosticOrigin>>,
}

/// Where an error found while loading an imported module is, in that
/// module's own source (see `Diagnostic::in_imported_module`).
#[derive(Debug, Clone)]
pub struct DiagnosticOrigin {
    /// What kind of error it is: "lex", "parse" or "type".
    pub kind: std::string::String,
    /// The imported module the error is in (the innermost one, for an error
    /// in a module imported by an imported module).
    pub module: std::string::String,
    /// Its file, or `None` for a builtin (stdlib) module.
    pub path: Option<std::path::PathBuf>,
    pub source: std::sync::Arc<str>,
    pub span: Option<Span>,
    /// The error as reported in that module, without the module prefix.
    pub message: std::string::String,
    /// The modules the import was reached through, outermost first (`[A]`
    /// for an error in `B` where the file being checked imports `A`, which
    /// imports `B`).
    pub via: Vec<std::string::String>,
}

impl Diagnostic {
    /// Whether `other` is the same error as this one: the same message at the
    /// same place. An error in a module imported along two paths is reported
    /// once for each; the path it was reached by doesn't count.
    pub(crate) fn is_same_error(&self, other: &Diagnostic) -> bool {
        match (&self.origin, &other.origin) {
            (Some(a), Some(b)) => {
                a.kind == b.kind
                    && a.module == b.module
                    && a.span == b.span
                    && a.message == b.message
            }
            (None, None) => self.span == other.span && self.message == other.message,
            _ => false,
        }
    }

    pub(crate) fn new(severity: Severity, message: impl Into<std::string::String>) -> Self {
        Diagnostic {
            severity,
            message: message.into(),
            span: None,
            origin: None,
        }
    }

    /// An error in the imported module `module` (a `kind` error: "type",
    /// "parse", ...), reported at `import_span`, the import that loaded it.
    /// `inner` is the error as that module's own check reported it, in
    /// `source` (read from `path`). An error that already has an origin
    /// (from a module that module imports) keeps it.
    pub(crate) fn in_imported_module(
        import_span: Span,
        kind: &str,
        module: &str,
        path: Option<&std::path::Path>,
        source: &str,
        inner: Diagnostic,
    ) -> Self {
        if inner.origin.is_some() {
            let mut d = inner.reached_through(import_span, module);
            d.message = format!("{kind} error in module '{module}': {}", d.message);
            return d;
        }
        Self::imported_module_error(kind, module, path, source, inner).with_span(import_span)
    }

    /// `in_imported_module` before the import is known: without a span.
    pub(crate) fn imported_module_error(
        kind: &str,
        module: &str,
        path: Option<&std::path::Path>,
        source: &str,
        inner: Diagnostic,
    ) -> Self {
        Diagnostic {
            severity: Severity::Error,
            message: format!("{kind} error in module '{module}': {}", inner.message),
            span: None,
            origin: Some(Box::new(DiagnosticOrigin {
                kind: kind.to_string(),
                module: module.to_string(),
                path: path.map(std::path::Path::to_path_buf),
                source: std::sync::Arc::from(source),
                span: inner.span,
                message: inner.message,
                via: Vec::new(),
            })),
        }
    }

    /// An error from loading `module` (or a module it imports), reported at
    /// `import_span`, the import of `module`.
    pub(crate) fn reached_through(mut self, import_span: Span, module: &str) -> Self {
        self.span = Some(import_span);
        if let Some(origin) = &mut self.origin
            && origin.module != module
            && origin.via.first().map(String::as_str) != Some(module)
        {
            origin.via.insert(0, module.to_string());
        }
        self
    }

    pub(crate) fn at(
        span: Span,
        severity: Severity,
        message: impl Into<std::string::String>,
    ) -> Self {
        Diagnostic {
            severity,
            message: message.into(),
            span: Some(span),
            origin: None,
        }
    }

    /// Convenience: error with no span.
    pub(crate) fn error(message: impl Into<std::string::String>) -> Self {
        Self::new(Severity::Error, message)
    }

    /// Convenience: error at a specific span.
    pub(crate) fn error_at(span: Span, message: impl Into<std::string::String>) -> Self {
        Self::at(span, Severity::Error, message)
    }

    /// Convenience: warning at a specific span.
    pub(crate) fn warning_at(span: Span, message: impl Into<std::string::String>) -> Self {
        Self::at(span, Severity::Warning, message)
    }

    pub(crate) fn with_span(mut self, span: Span) -> Self {
        if self.span.is_none() {
            self.span = Some(span);
        }
        self
    }
}

impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

/// Why a module could not be loaded: every error found in it, each where it
/// is (or the one reason it could not be read or found).
#[derive(Clone, Debug)]
pub struct ModuleErrors(pub Vec<Diagnostic>);

impl From<Diagnostic> for ModuleErrors {
    fn from(d: Diagnostic) -> Self {
        ModuleErrors(vec![d])
    }
}

impl ModuleErrors {
    /// Add `errors`, leaving out any already here (see
    /// `Diagnostic::is_same_error`).
    pub(crate) fn extend_unique(&mut self, errors: impl IntoIterator<Item = Diagnostic>) {
        for e in errors {
            if !self.0.iter().any(|seen| seen.is_same_error(&e)) {
                self.0.push(e);
            }
        }
    }

    /// The errors of `module`, imported at `import_span` (see
    /// `Diagnostic::in_imported_module`).
    pub(crate) fn in_imported_module(
        import_span: Span,
        kind: &str,
        module: &str,
        path: Option<&std::path::Path>,
        source: &str,
        errors: Vec<Diagnostic>,
    ) -> Self {
        ModuleErrors(
            errors
                .into_iter()
                .map(|e| Diagnostic::in_imported_module(import_span, kind, module, path, source, e))
                .collect(),
        )
    }

    /// See `Diagnostic::reached_through`.
    pub(crate) fn reached_through(self, import_span: Span, module: &str) -> Self {
        ModuleErrors(
            self.0
                .into_iter()
                .map(|e| e.reached_through(import_span, module))
                .collect(),
        )
    }
}

/// Why an import failed, and whether the module's names were imported anyway
/// (a module with errors whose declarations were all registered).
pub(crate) struct ImportFailure {
    pub errors: ModuleErrors,
    pub names_imported: bool,
}

impl From<ModuleErrors> for ImportFailure {
    fn from(errors: ModuleErrors) -> Self {
        ImportFailure {
            errors,
            names_imported: false,
        }
    }
}

impl From<Diagnostic> for ImportFailure {
    fn from(d: Diagnostic) -> Self {
        ModuleErrors::from(d).into()
    }
}

impl std::fmt::Display for ModuleErrors {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let messages: Vec<&str> = self.0.iter().map(|d| d.message.as_str()).collect();
        f.write_str(&messages.join("\n"))
    }
}

#[cfg(test)]
mod render_tests {
    use super::*;

    #[test]
    fn qualified_render_distinguishes_same_bare_name() {
        let a = Type::Con("A.Foo".into(), vec![]);
        let b = Type::Con("B.Foo".into(), vec![]);
        // Bare Display collapses both to `Foo`...
        assert_eq!(a.to_string(), "Foo");
        assert_eq!(b.to_string(), "Foo");
        // ...but the qualified renderer keeps them distinct.
        assert_eq!(render_type_qualified(&a), "A.Foo");
        assert_eq!(render_type_qualified(&b), "B.Foo");
    }

    #[test]
    fn qualified_render_recurses_into_args() {
        let inner = Type::Con("Std.Int.Int".into(), vec![]);
        let dict = Type::Con("Std.Dict.Dict".into(), vec![inner.clone(), inner]);
        assert_eq!(
            render_type_qualified(&dict),
            "Std.Dict.Dict Std.Int.Int Std.Int.Int"
        );
    }
}
