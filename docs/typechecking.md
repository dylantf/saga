# Typechecking

## Overview

The typechecker lives in `src/typechecker/` and is driven by `Checker::check_program` in `src/typechecker/check_decl.rs`.

At a high level, typechecking is:

1. A small number of ordered **module-level passes**
2. One large **body-checking / inference pass**
3. A few **final validation and warning passes**

For a single module, it is reasonable to describe the pipeline as:

- **7-8 core semantic passes**
- **Around 12-15 stages total** if you count sub-passes, validation sweeps, and warning cleanup

That distinction matters because most of the checker is not implemented as many whole-AST passes. Instead, a lot of the detailed work happens during one recursive expression-inference walk.

## Entry Points

- `src/typechecker/check_decl.rs`
  - `check_program`
  - `check_program_inner`
- `src/typechecker/infer.rs`
  - `infer_expr`
- `src/typechecker/check_module.rs`
  - `typecheck_import`

`check_program` is the public entry point. `check_program_inner` runs the main typechecking pipeline. `typecheck_import` recursively typechecks imported modules using the same machinery.

## Pass Summary

### 0. Local Type Name Seeding

Before the named passes begin, `check_program_inner` does a quick scan of the module and inserts local type and record names into `scope_map.types`.

Purpose:

- Let local types resolve during later declaration registration
- Ensure local types shadow imported ones

This is best thought of as a setup pre-pass rather than a full semantic pass.

### 1. Definition Registration

Implemented by `register_definitions` in `src/typechecker/check_decl.rs`.

This is the first major pass and it has two sub-passes.

### 1a. Register types, records, effect stubs, and traits

This sub-pass registers:

- ADT type definitions
- Record definitions
- Effect names and effect type parameters, but not operation signatures yet
- Trait definitions and trait methods

Purpose:

- Populate the constructor environment
- Populate record metadata
- Populate trait metadata and trait method schemes
- Make effect names available before their operations are processed

### 1b. Fill in effect operation signatures

After all effect names are known, the checker goes back over effect declarations and registers each operation signature.

Purpose:

- Allow forward references between effects in the same module
- Finish effect metadata now that all effect names exist
- Check that an operation's open rows are the effect's declared callback row
  (`effect Twice {..r}`), and that it does not list that row in its own
  `needs` (`check_op_rows`)

### 2. Import Processing

Implemented by `process_imports` in `src/typechecker/check_decl.rs`, which calls `typecheck_import` in `src/typechecker/check_module.rs`.

This pass:

- Resolves each import
- Loads, parses, derives, desugars, and typechecks acyclic imported modules on demand
- Detects cyclic import SCCs and resolves sibling imports through pre-inference
  `ModuleHeader`s before typechecking bodies
- Caches module exports and codegen metadata
- Merges imported names into the current checker state
- Maps exposed import aliases to their origin identities, e.g.
  `import Math (add as plus)` makes the user-visible `plus` resolve to
  canonical `Math.add`
- Collects function, type, trait, effect, and handler re-exports from `pub` import items,
  preserving origin identities so facades do not create duplicate semantic
  definitions

Important detail:

- Acyclic imported modules recursively run the same typechecking pipeline
- Cyclic sibling modules share only the header-supported surface across the
  cycle: types, constructors, records, grounded re-exports, and explicitly
  annotated functions that do not carry trait/effect/handler requirements
- A cached prelude snapshot is reused so imports do not repeatedly rebuild the prelude

For the full module-system rules and cyclic-boundary limitations, see
`docs/module-system.md`.

### 3. Name Resolution

After imports are processed and definitions are registered, the checker runs the standalone resolve pass:

- `src/typechecker/resolve.rs`
  - `resolve_names`

This records semantic identities in `ResolutionResult` using the accumulated
`ScopeMap`. The AST stays mostly source-shaped; imported aliases resolve by
mapping the user-visible spelling to the origin's canonical identity.

Purpose:

- Resolve imported values, constructors, traits, and effect qualifiers to canonical names
- Preserve shadowing by leaving local bindings alone

This is a real pass, but it is narrow in scope: it prepares the AST for inference rather than performing type inference itself.

See `docs/name-resolution.md` for the full design.

### 4. External Function Registration

Implemented by `register_externals` in `src/typechecker/check_decl.rs`.

This pass registers `@external` function signatures in the environment so they are available to later checking, including impl method bodies.

It:

- Converts user-written type annotations into internal `Type`
- Rejects illegal `needs` clauses on externals
- Attaches `where` constraints to the resulting schemes

### 5. Function Annotation Collection

Implemented by `collect_annotations` in `src/typechecker/check_decl.rs`.

This pass walks `FunSignature` declarations and converts them into internal type schemes.

It collects:

- Function type annotations
- Declared effect rows from `needs`
- Open effect row variables like `..e`
- `where`-clause trait constraints

It also seeds the function environment with annotated schemes before function bodies are checked.

Purpose:

- Let annotations guide inference
- Preserve declared effect information on function arrows
- Record explicit trait constraints before body checking starts

### 6. Function Pre-Binding

Implemented by `pre_bind_functions` in `src/typechecker/check_decl.rs`.

This pass assigns each function name a fresh placeholder type and inserts it into the environment if needed.

Purpose:

- Support recursion and mutual recursion
- Ensure function names are available while their bodies are being checked

Annotated functions still get a fresh placeholder in `fun_vars`, but their declared schemes are already in the environment from the annotation pass.

### 7. Impl Registration and Impl Body Checking

Implemented by `register_all_impls` in `src/typechecker/check_decl.rs`, with most trait logic in `src/typechecker/check_traits.rs`.

This pass:

- Registers trait impls
- Checks impl headers for validity
- Verifies required methods exist
- Rejects duplicate or extra methods
- Typechecks each impl method body against the corresponding trait method signature
- Checks impl `needs` clauses against effects used in method bodies

Although it is called a registration pass, it is already doing real body checking for impl methods.

### 8. Main Declaration / Body Pass

This is the largest pass in the pipeline. It is the main loop inside `check_program_inner`.

It:

- Walks all declarations in source order
- Groups consecutive `FunBinding`s with the same name into a single function
- Sends function groups to `check_fun_clauses`
- Sends non-function declarations to `check_decl`

This is where most user code is actually inferred and checked.

## Function Body Checking

The core routine for top-level functions is `check_fun_clauses` in `src/typechecker/check_decl.rs`.

For each function, it roughly does the following:

1. Determine arity and create fresh parameter/result types
2. If there is an annotation, unify the fresh types with it up front
3. Register `where` bounds for the function's type variables
4. Enter an isolated inference scope for effects and ambiguity tracking
5. Check each clause:
   - bind clause patterns
   - check the guard (must be pure; see "Effect checking")
   - infer the body
   - unify clause result with the function result type
6. Merge and normalize the effects used by all clauses
7. Run multi-clause exhaustiveness and redundancy checking when needed
8. Compare inferred effects against the declared `needs` row
9. Check that the signature's type variables are still abstract (see below)
10. Detect ambiguous field access that remained unresolved
11. Build the final function type
12. Generalize it into a scheme
13. Partition trait constraints into scheme constraints vs deferred concrete constraints

This is the heart of top-level function checking.

### Signature type variables are rigid

A type variable written in a signature stands for any type, chosen by whoever
uses the declaration, as in Haskell. `fun f : a -> a` with `f x = 1` is an
error, not a function of type `Int -> Int`: impl method bodies (and other
modules) are checked against the declared signature, possibly before the body,
so a narrower body would be used at types it does not support.

There is no rigid type variable in `Type`. The annotation's variables are
ordinary unification variables, and `check_signature_vars_abstract` runs once
the body has been inferred: each variable the annotation names must still be a
variable (not pinned to a type) and distinct from the others (not merged). It
runs for:

- top-level function signatures (`check_fun_clauses`), over the names in
  `fun_type_param_vars`. Row variables (`..e`) and effect arguments have their
  own checks (`check_rigid_row_vars_abstract`,
  `check_effect_arg_vars_abstract`); an effect argument left out
  (`needs {Fail}`) is a hole the body fills in.
- impl method bodies: the method's own variables (`b` in
  `fun wrap : a -> b -> b`, named via `TraitMethodInfo::type_var_names`) and
  the impl header's (`a` in `impl Show for Box a`). Variables standing for the
  trait's parameters are replaced by the impl's types first.
- local annotations, `let x : T = e` and `(e : T)` (`coerce_to_annotation`).
  Only variables the annotation introduces count; a name already in scope from
  the enclosing signature (`outer_named_type_vars`) is that signature's
  variable. A local variable must also not be tied to the surroundings (the
  environment's free variables), since nothing generalises it on the way out.

## Expression Inference Is Mostly One Recursive Pass

Expression checking is centered on `infer_expr` in `src/typechecker/infer.rs`.

This is not a sequence of many whole-program passes. It is one recursive walk over each expression tree, with local checks interleaved.

`infer_expr` handles:

- literals, variables, constructors
- applications
- operators
- `if`
- blocks
- lambdas
- `case`
- records
- effect calls
- `with`
- `resume`
- tuples
- qualified names
- `do`
- `receive`
- ascriptions
- inline handler expressions
- bitstrings

During this recursive walk, the checker also accumulates:

- type equalities for unification
- trait constraints
- effect usage
- LSP/reference metadata

## Local Analyses Triggered During Inference

Several important analyses happen during expression inference or body checking, but they are not separate compiler-wide passes.

### Pattern binding

Implemented in `src/typechecker/patterns.rs` by `bind_pattern`.

Used for:

- function parameters
- `let`
- `case` arms
- `do` bindings
- handler arms

### Exhaustiveness and redundancy

Implemented mainly in:

- `src/typechecker/patterns.rs`
  - `check_exhaustiveness`
  - `check_do_exhaustiveness`
- `check_fun_clauses` in `src/typechecker/check_decl.rs`

Used for:

- `case`
- `do ... else`
- multi-clause function definitions

These checks use Maranget-style usefulness/exhaustiveness logic, but they run at the point where the relevant expression or function is being checked.

### Effect checking

Implemented across:

- `src/typechecker/infer.rs`
- `src/typechecker/effects.rs`
- `src/typechecker/handlers.rs`

Key behavior:

- effect calls emit effect entries into the current effect accumulator
- applications perform callback-effect absorption logic
- lambdas isolate body effects, then attach them to the resulting function type
- `with` subtracts handled effects and re-emits escaping ones
- an effect with a callback row carries what its operations' callbacks perform as its last argument (`Twice {Ask}`): a perform charges it, the performs in one body join their rows, a declared row must name it (`check_callback_row_declared`), and the `with` handling the effect performs it (see "Callback Rows" in `docs/effect-implementation.md`)
- function and handler bodies are checked against declared `needs` rows using `check_effects_via_row`
- guards are pure: every guard (`case` arm, `receive` arm, top-level function clause, local `let` function clause) goes through `check_guard` in `infer.rs`, which infers the guard under its own effect accumulator and requires the resulting row to be the empty row. A named effect in it is an error ("Effect calls are not allowed in guard expressions: this guard needs {...}"), whether it comes from an `op!`, an effectful function, or an effectful function value; so is an open tail that belongs to an enclosing declared signature (`..e`), since the caller chooses what it holds. Any other open tail is an inference variable and is bound to the empty row, so an unannotated parameter called in a guard is inferred as a pure function. An effect handled inside the guard (`when (f x with h) == 1`) never reaches the guard's row and is allowed.

### Handler checking

Implemented in:

- `src/typechecker/handlers.rs`
- `register_handler` in `src/typechecker/check_decl.rs`

This includes:

- checking handler arms against effect operation signatures
- checking handler return clauses
- checking handler `needs`
- computing which effects are handled and which still escape
- inferring the resulting `Handler` type

**What `resume` performs.** Resuming runs the rest of the handled computation
under the same handler, then the `return` clause, so `resume` performs
`R = (inner − handled) ∪ eff(return clause) ∪ eff(arms) ∪ needs` (Koka's
HANDLE rule), and a function an arm builds around it (`get () = fun s ->
(resume s) s`) carries `R` on its arrow. For an inline `with`, `R` is that
row with a slack tail `ρ_arm` that takes the arms' effects; for a named
handler, the computation is unknown at the declaration, so `R = needs ∪
..ρ_R`, where `ρ_R` is rigid while the arms are checked and is bound to
what the computation leaves unhandled at each `with`. An arm that lets a
resuming function reach a place that allows only some named effects is
rejected. One that puts it where no effects are allowed (a pure function
field, as in a state-passing `type Step a = Step (S -> (a, S))`) closes
`ρ_R` to `{}`: the declaration is accepted with
`HandlerInfo::resume_row_closed`, and every `with` installing it (directly,
through a `let` alias or an `if` over handlers) requires the computation to
leave nothing unhandled (`require_nothing_unhandled`: an inference tail is
closed, named effects or a declared row variable are an error at that
`with`). Such a handler is not passed as a `Handler` value. The
answer type gets one slack tail per arrow of its spine, which takes what
the arms' function values perform; all slack is closed to `{}` once the
`with` (or the handler declaration) has been checked, so a `with` whose
arms do not resume under a function keeps its old type. The variables of
`resume`'s argument, answer type and `R` are monomorphic inside the arm
(`generalize`). See `docs/planning/resume-typing.md`.

**Effect rows at coercion positions.** At a coercion position (a call
argument, an annotated `let`, a return, a literal's element, a branch),
directly on the coerced value's arrows, a row that involves a declared row
variable (`..e` of a signature, a where-bound type's row) or a slack
variable is compared by inclusion (`subsume_rows`): nothing is bound when
`actual ⊆ expected` already holds, and what is missing goes into a tail of
the expected row that may grow (slack first), never into a declared one.
Rows of inference variables only are unified as equal, which is one way for
the inclusion to hold. Elsewhere closed rows must be equal. A declared
open row must also name every effect the body performs (`..e` is the
caller's). Handler values that reach a `with` only through their `Handler
E` type must be uniform: no `return` clause but the identity, arms that do
not decide the answer type, and no closed `ρ_R` (`check_handler_value`).

**What a handler value performs.** A `Handler` type carries what its arms
perform, `Handler E needs {X}` (`Type::handler`: the row is its last
argument, a `Unit -> Unit` arrow with that row, so that it is substituted,
unified and generalized like any other). A declared handler's value has its
declaration's `needs`; a handler expression's has its `needs` and what its
arms perform. Building one performs nothing: the `with` that installs it
provides its `needs`, from the declaration (a declared handler named by the
`with`) or from the value's type. In a signature, `needs` directly after a
`Handler ...` type belongs to it (`fun mk : Int -> Handler Log needs
{IO}`); a function returning one that itself performs puts it in
parentheses (`Unit -> (Handler Log needs {IO}) needs {Ref}`). The row of a
value's own `Handler` type is compared by inclusion at coercion positions,
as a function's own arrow is (a handler that needs less can be used where
one that needs more is expected), branches that disagree get the union of
their rows (`join_branch_types`, which binds nothing), and a tail on a
returned handler's row counts as forwarding a callback's tail.

### Trait constraint collection

Trait constraints are generated throughout inference, especially for:

- operators like `+`, `==`, `<`, `<>`
- trait method calls
- where-bounded polymorphic values
- handler where constraints

Many of these constraints are pushed into `trait_state.pending_constraints` during inference and solved later.

### Multi-Parameter Traits

Saga traits may have more than one type parameter:

```saga
trait Selectable selection row {
  fun to_row : selection -> row
}
```

There is no functional-dependency annotation: the extra trait parameters are
resolved through ordinary unification and impl selection, not through a solver
that *improves* one parameter from another. In practice this means a call's
extra parameters must be pinned by the impl target, by a result annotation, or
by the surrounding context, rather than being inferred from the self type alone.

#### Representation

Impl registration stores multi-parameter information in `ImplInfo`:

- `trait_type_args`: the non-self trait arguments as full `Type`s
- `target_pattern`: the structured impl target pattern, if the impl target is
  not just a plain named type
- `param_constraints_by_var_with_args`: conditional impl constraints whose
  required trait also has extra arguments

For example:

```saga
impl Selectable a for (Box a) where {a: Show} { ... }

impl Selectable (Wrap out) for (Wrap field)
  where {field: Selectable out}
{ ... }
```

The first impl stores `a` as the `Selectable` extra argument and also inside
the `Box a` target pattern. The second stores a conditional constraint that
must later push `Selectable field out`, preserving the `out` extra through the
constraint chain.

Both conditional-constraint syntaxes feed the same metadata:

```saga
where {field: Selectable out}
where {Selectable field out}
```

The old bound form (`field: Selectable out`) is still common in hand-written
code. The bare where-app form (`Selectable field out`) is useful when a fresh
existential type variable appears only in a constraint chain.

#### Pending Constraints

During inference, trait method instantiation and where-bound calls produce
pending constraints shaped roughly as:

```rust
(trait_name, trait_type_arg_types, self_type, span, node_id)
```

For `to_row b` under the `Selectable` trait, the self type might be `Box Int`
and the extra trait argument `Int`.

`check_pending_constraints` solves these constraints after the relevant
expression or declaration has had a chance to push more unifications into the
substitution. This delay is important: result annotations and record field
expectations often determine the extra parameter only after the method call has
been inferred.

#### Concrete-Self Solving

When the self type resolves to a concrete `Type::Con`, the solver tries impl
selection in layers:

1. Exact impl-table lookup by `(trait, extra arg heads, self type head)`.
2. Structured-pattern lookup for impls with the same trait and self head. This
   matches `target_pattern` against the concrete self type, substitutes
   pattern variables into `trait_type_args`, and checks the requested extras.
   This is what lets `Selectable Int for Box Int` resolve through the impl's
   `Box a` target pattern.

After an impl is selected, its conditional constraints are pushed back into
`pending_constraints`. For structured targets, the stored pattern substitution
is used so a constraint like `where {field: Selectable out}` becomes a concrete
child constraint such as `Selectable (Wrap Int) Int`.

There is no separate functional-dependency improvement step: if an extra trait
parameter is still an unresolved type variable after impl selection and
unification, the constraint simply stays unsolved (and is reported as an
ambiguous/undetermined constraint) rather than being pinned by a fundep rule.

#### Abstract-Self Solving

When the self type is still a type variable, the solver checks whether the
variable is covered by the enclosing function's where bounds. For
multi-parameter bounds, `where_bound_trait_args` stores the extra arguments, so
the required extras at the call site can be unified with the extras promised by
the function signature.

For example:

```saga
fun project : selection -> row
  where {
    selection: Selectable row,
  }
```

Inside `project`, calls can discharge `Selectable selection row` against the
where-bound evidence instead of selecting a concrete impl. The elaborator will
later turn that evidence into a dictionary parameter.

#### Evidence and Runtime Shape

Multi-parameter traits do not change runtime dictionary layout. Once a
constraint is solved, `TraitEvidence` records:

- the trait name
- the self type or polymorphic where-bound variable
- the resolved extra trait arguments
- the source `NodeId` that needs the evidence

Elaboration uses the extra arguments as part of the dictionary key. A concrete
`Selectable (Box Int) Int` and a polymorphic `Selectable selection row` both
lower through normal dictionary passing; the extra argument only tells the
typechecker which dictionary the constraint refers to.

### 9. Post-Body Validation Inside `check_program_inner`

After the main declaration/body pass, `check_program_inner` runs several validation steps.

### `main` effect validation

Checks that `main` does not declare or infer unhandled effects.

### `main` trait validation

Checks that `main` does not have unresolved trait constraints, since there is no caller to supply dictionaries.

### Annotation-without-body validation

Checks for function annotations that do not have a matching body, except for allowed bodyless cases such as certain builtins/externals.

### Deferred trait constraint solving

Implemented by `check_pending_constraints` in `src/typechecker/check_decl.rs`.

This is the final semantic validation pass for deferred trait requirements.

It:

- resolves type variables through the final substitution
- consults `where` bounds
- checks impl availability for concrete types
- may trigger more constraints through conditional impls
- records trait evidence used later by elaboration

This pass loops until no pending constraints remain.

### 10. Warning and Cleanup Passes

After `check_program_inner` returns, `check_program` runs three cleanup passes:

### Unused function check

Implemented by `check_unused_functions` in `src/typechecker/mod.rs`.

Warns about private top-level functions that are never referenced.

### Unused variable check

Implemented by `check_unused_variables` in `src/typechecker/mod.rs`.

Warns about local bindings that are never referenced.

### Warning zonking

Implemented by `zonk_warnings` in `src/typechecker/mod.rs`.

This applies the final substitution to deferred warning data and emits only warnings that are still valid after inference has settled.

Examples:

- discarded non-`Unit` values
- unused variables
- unused functions
- declared-but-unused effects

## Counting Passes

If you want one simple number, the cleanest approximation is:

- **7-8 core passes per module** before cleanup
- **12-15 stages total** if you count:
  - the definition sub-passes
  - the resolve pass
  - final `main` validations
  - deferred trait solving
  - warning cleanup passes

The most important nuance is this:

- The checker is **not** implemented as 12-15 independent whole-program traversals
- It is better described as a handful of setup/validation passes wrapped around **one large recursive inference pass**

## File Guide

- `src/typechecker/check_decl.rs`
  - top-level pipeline
  - function checking
  - annotation collection
  - impl registration
  - deferred trait solving
- `src/typechecker/infer.rs`
  - expression inference
  - application logic
  - block checking
- `src/typechecker/patterns.rs`
  - pattern binding
  - exhaustiveness and redundancy
- `src/typechecker/handlers.rs`
  - `with` checking
  - handler effect subtraction
- `src/typechecker/effects.rs`
  - effect lookup
  - effect row checking
- `src/typechecker/check_traits.rs`
  - trait registration
  - impl checking helpers
- `src/typechecker/check_module.rs`
  - import typechecking
  - module export injection
- `src/typechecker/mod.rs`
  - checker state
  - warning cleanup

## Short Version

Per module, the typechecker does a handful of setup passes, one big declaration/body inference pass, one deferred trait-solving pass, and a few warning sweeps. Most of the real work happens inside `check_fun_clauses` and `infer_expr`, with exhaustiveness, effects, handlers, and pattern checks firing as local analyses during that inference walk rather than as separate whole-program passes.
