# Work order: operations that take a callback

Status: implemented in the compiler (2026-12-07, branch `callback-rows`):
option (b) below, "the callback runs where the operation is handled", with
the design decisions recorded under "Decisions". What is left is under
"Remaining". The design as built is described in
`docs/effect-implementation.md` ("Callback Rows", "Effect-Operation
Callbacks", "Operations that carry a callback").

## The bug

An effect operation whose argument is an effectful callback (a tagged
closure) is performed *in place* (`lifted/6` in
`src/stdlib/evidence.bridge.erl`): its handler's arm runs on top of whatever
non-fused `with` sits between the operation and the handler. The arm's
`resume` then ends at that inner `with` instead of at its own `with`. Every
other operation is suspended to its handler, and its arm runs at its own
`with`.

What goes wrong:

1. **Code after `resume` is dropped.** The inner `with` doesn't need to have
   anything to do with the callback. The program below passes `check`.
   Today it prints `main: 106`: the outer arm's lines after `resume` never
   run. The correct output is `main: 1060`, the same as the outer handler
   gives with no inner `with`.

   ```saga
   effect Twice { fun twice : (Unit -> Int needs {..r}) -> Int needs {..r} }
   effect Ask { fun ask : Unit -> Int }
   effect Other { fun other : Unit -> Int }

   handler outer for Twice {
     twice f = {
       let x = f ()
       dbg ("outer: f () returned " <> show x)
       let s = resume x
       dbg ("outer: resume returned " <> show s)
       s * 10
     }
   }

   fun body : Unit -> Int needs {Twice, Ask}
   body () = {
     let v = (twice! (fun () -> ask! ()) + other! ()) with {
       other () = {
         let r = resume 1
         dbg ("inner(other): resume returned " <> show r)
         r
       }
     }
     dbg ("body: inner with returned " <> show v)
     v + 100
   }

   main () = dbg ("main: " <> show ((body () with outer) with { ask () = resume 5 }))
   ```

   Correct output:

   ```
   outer: f () returned 5
   inner(other): resume returned 6
   body: inner with returned 6
   outer: resume returned 106
   main: 1060
   ```

2. **A type-checked program crashes.** When the inner `with` handles the
   callback's effect, the outer arm's `resume` receives the inner `with`'s
   value. With an outer answer type of `String` and an inner `with` over an
   `Int`, `"got " <> s` fails at runtime with `bad argument`.

3. **Resuming twice** in the outer arm loses resumptions in the same way.

Code after `resume` is part of the language: the guide's `collecting`
handler (`let (v, errs) = resume (); (v, err :: errs)`) depends on it, and
the arm's final value is the value of the `with`.

## Why it is done in place, and why that can't be kept

Today's typing says the callback's open row (`..r`, which is also the
operation's `needs`) is performed *where the operation is called*. A `with`
between the call and the operation's handler may therefore handle the
callback's effects. The runtime honours that by keeping the arm on top of
that `with`. But the arm's `resume` has to run outside it.

No consistent semantics has both (investigated 2026-12-07):

- **The same inner handler serves the callback while the outer arm runs
  outside.** The inner arm's `resume` would be delimited by a point inside
  the continuation the outer arm holds. If the outer arm calls `f` after its
  `resume`, or resumes twice, that inner `resume` never returns or runs twice.
- **A fresh copy of the inner handler around the callback** ("weaving", as in
  scoped effects). Type-safe only if the inner arms work at any answer type.
  Saga types an arm at its `with`'s answer type.
- **Restricting such arms to tail `resume`.** Rejected by the owner as an
  unnecessary limitation.

## Decided semantics (option b; OCaml 5, Koka, Effekt)

- An operation that takes a callback is suspended to its handler like any
  other operation. The arm runs at its own `with`. Its `resume` runs the rest
  of that `with`'s computation and returns its result.
- When the arm calls the callback, the callback runs *there*:
  - the effects named in the callback parameter's type (e.g. `Postgres`,
    `Rollback e` in saga_pgo's `transaction`) are provided by the arm (it
    calls the callback under its own handlers);
  - the callback's open row (`..r`) goes to the handlers around the handler's
    `with`, not to any `with` between the operation and its handler, and not
    to the handler's own `with`.
- A `with` between the operation and its handler therefore cannot handle the
  callback's open-row effects. The typechecker must reject a program that
  relies on that.

Under this semantics the crash example (2) is a type error at the inner
`with`. Moving the `Ask` handler outside `outer` makes it run: `f ()` gets the
outer `Ask` handler's value.

## Decisions

1. **How the callback row appears in effect rows.** DECIDED (2026-12-07):
   the row argument `Twice {Ask}`, read precisely (plain `Twice` is
   `Twice {}`). Rejected: a conservative reading of `needs {Twice, Ask}`
   (assume `Ask` may come through the callback). It is sound without syntax
   but rejects `(do_work () with console_log) with pg_transaction` when
   `do_work` logs directly.

   The typechecker must
   carry, in types, which effects reach the handler of an operation through
   its callback. Otherwise a function's signature (`needs {Twice, Ask}`)
   doesn't say whether its `Ask` came from a callback, and a `with {ask}`
   around a call to it can't be judged. Proposal:
   - the row becomes an argument of the effect in rows: `Twice {Ask}`
     ("`Twice`, whose callbacks perform `Ask`");
   - plain `Twice` means `Twice {}`;
   - a wrapper is written `transaction : Connection -> (Unit -> … needs {Postgres, Rollback e, ..r}) -> … needs {Transaction {..r}}`,
     instead of `needs {Transaction, ..r}`.

   Alternatives: `Twice needs {Ask}` (parallel to `Handler E needs {X}`, but
   that nests `needs` inside `needs`), or a separate marker.
2. **How the row is declared on the effect.** DECIDED: explicit.
   - **Implicit:** an operation's own row variable that appears both in a
     callback parameter and in the operation's `needs` becomes the effect's
     callback row. Operation declarations stay as they are.
   - **Explicit:** `effect Twice {..r} { fun twice : (Unit -> Int needs {..r}) -> Int }`.

   Either way there is one callback row per effect, shared by its operations
   (one application per family). An effect with two callback operations
   shares the row. Recommend: explicit, as it says what the row is for.
3. **Joining rows.** DECIDED: union. Two performs of the same effect in one function with
   different callback rows (`Twice {Ask}` and `Twice {Log}`): union them
   (`Twice {Ask, Log}`) by inclusion, like the call rows introduced in
   45249b01. Equality would be the false error fixed there. Recommend: union.
4. **What a `with` charges.** Follows from 1 (no separate decision). A `with` handling `Twice {R}` adds `R` to its
   result row, as it adds a handler value's `needs` (073f0d45). Inside an
   arm, `R` is abstract: the arm may call the callback, but can't assume
   anything about `R`.
5. **BEAM-native callbacks** (`spawn` with `beam_actor`, `Std.AtomicRef`).
   DECIDED: name `Process`, `Monitor`, `Link`, `Timer` in `spawn`'s callback
   type; swap the handlers in example 51.
   - Under (b) a spawned closure's open row goes to the handlers around the
     `beam_actor` `with`.
   - The effects `beam_actor` itself provides to the spawned closure
     (`Process`, `Monitor`, `Link`, `Timer`) must then be named in `spawn`'s
     callback parameter (`{Actor msg, Process, Monitor, Link, Timer, ..e}`), as
     the arm provides them.
   - Confirm this, and confirm how the open row reaches another process
     (`process_thunk` copies the reroot bindings today).

## Work

1. **Typechecker** (`src/typechecker/`: `effects.rs`, `infer.rs`,
   `handlers.rs`, `unify.rs`, `check_decl/`, `core.rs` Display, headers and
   imports for cross-module):
   - carry the callback row on effect entries. The representation can follow
     `Type::handler`, which stores a row as a type argument;
   - a perform of a callback operation emits `E {R}`, with `R` the
     instantiated callback row;
   - effect subtraction at a `with`: a `with` handling `E` removes `E {R}` and
     adds `R`. Any other `with` leaves `R` inside `E {..}` untouched. This
     falls out of `R` living inside the `E` entry rather than at the top of
     the row;
   - signatures: parse and convert the chosen syntax, including in effect
     declarations if explicit; display it; formatter, docs generator, LSP;
   - remove the old rule that the operation's own `needs {..r}` is performed
     at the call site;
   - error message at the inner `with` (or at the function) saying the
     effect reaches the handler through the callback of `twice!`.
2. **Runtime** (`src/stdlib/evidence.bridge.erl`):
   - `lifted/6`: drop the in-place branch, so callback operations suspend
     like the rest;
   - review `handler_for`/`current_handler` uses that only existed for the
     in-place case.
3. **Codegen:**
   - the callback overlay goes away: the callback uses the evidence it is
     called with. Affected:
     - `append_tail` in `src/codegen/lower/evidence.rs` and the bridge;
     - `function_value_captured_evidence` and `callback_tail_binding` in
       `src/codegen/lower/exprs/dispatch.rs`;
     - `restore_function_value_captured_evidence` in
       `src/codegen/lower/effects/call.rs`;
     - the wrapper for non-lambda callback values;
   - check `saga_runtime:apply_n/2`'s comment and behaviour for tagged
     closures passed to operations (`src/stdlib/runtime.erl`).
4. **Stdlib and examples:**
   - `src/stdlib/Actor.saga` `spawn` (decision 5);
   - `Std.AtomicRef`;
   - examples 29, 30, 47, 51 (swap `with {ets_ref, beam_actor}` so nothing
     sits between `spawn!` and `beam_actor`), 52 and 63;
   - every effect in stdlib whose operations take callbacks.
5. **Tests:**
   - rewrite the tests that encode the perform-site semantics, in
     `tests/effect_property_tests.rs`:
     - `callback_overlay_*` (lines ~4181–4302);
     - `callbacks_across_a_delimited_with`;
     - `callback_operation_aborted_by_outer_handler`;
     - `spawn_inside_delimited_with_runs_lifted_operations`;
   - add runtime tests with exact output:
     - the program above (`main: 1060`);
     - the tail-resume outer arm;
     - an outer arm resuming twice;
     - an inner `with` aborting while the outer arm runs;
     - code after `resume` in a `finally` arm;
   - typechecker tests: the crash example (2) rejected at the inner `with`;
     wrappers; cross-module signatures; union of callback rows (decision 3);
   - function-shape matrix and core snapshot: re-bless after reviewing the
     differences.
6. **Docs:**
   - `docs/effect-implementation.md`:
     - "Effect-Operation Callbacks With Open Tails" (describes the overlay and
       the perform-site rule, both going away);
     - "Operations that carry a callback";
     - "Known gaps";
   - `docs/typechecking.md`;
   - website guide (effects chapter, handler patterns), and
     `npm run generate-llms-txt` in saga-website.
7. **User projects**, after the compiler change (check only; build kraken
   and saga_http; no databases):
   - kraken and sesh-importer:
     - a transaction body performs `Repo`, which under (b) must be provided
       by the arm. Name `Repo` in `Repo.transaction`'s callback row (or the
       new syntax's equivalent);
     - kraken's transaction arms install `body_repo` around `body ()`, so
       that matches;
   - saga_pgo: `transaction`'s signature in the new syntax;
   - saga_http: `spawn` users;
   - edda: re-check.

## Remaining

- **User projects** (edits verified on temp copies only; check and
  compile-only builds pass, no databases touched):
  - saga_pgo `lib/SagaPgo.saga`: `pub effect Transaction {..r} { ... }`, drop
    `needs {..r}` from the `transaction` operation, and the wrapper's
    `needs {Transaction, ..r}` becomes `needs {Transaction {..r}}`.
  - kraken `lib/Query.saga`: `pub effect Repo {..r} { ... }`, the
    `transaction` operation's callback `needs {Repo, Rollback e, ..r}`
    without its own `needs {..r}`, and the wrapper `transaction`'s
    `needs {Repo, ..r}` becomes `needs {Repo {..r}}`.
  - saga_http `lib/Http.saga`: `serve` and `serve_streaming` (and the two
    other functions with the same row) `needs {Process {Server}, ...}`.
  - sesh-importer and edda: no change (edda's three errors predate this).
- **Website** (saga-website): done on 2026-12-07, uncommitted there. The
  changes:
  - a new "Operations That Take Callbacks" section in advanced effects;
  - notes in concurrency, refs and handler patterns;
  - regenerated stdlib pages and `llms-full.txt`.

  Still to do: `npm run sync-ecosystem` once saga_pgo has the new signature,
  for its reference page.
- `examples/64-callback-operations.saga` shows the semantics end to end.
- Behaviour change to tell users of kraken: a transaction body's queries
  now go to the transaction's `body_repo` (named in the callback's type, so
  the arm provides it). They used to go to the repository around the
  `transaction!` (the callback took `Repo` from where it was performed),
  which uses the same connection, so the only visible difference is that a
  nested `transaction` inside a body is now rejected by `body_repo`
  (`NestedTransaction`) instead of starting a nested pgo transaction.

## References

- Prototype of the typechecker rule, approximate and uncommitted: worktree
  `.claude/worktrees/agent-a4484597134b71651`, branch
  `worktree-agent-a4484597134b71651`, new file
  `src/typechecker/callback_prov.rs` (tracks provenance per perform. It has
  known gaps: lambdas counted where written, handler and impl bodies
  ignored). Useful for the list of what breaks, not as the implementation.
  Remove the worktree when done.
- `docs/effect-implementation.md`: "The Continuation of a `with`",
  "Operations that carry a callback", "A `resume` in another frame".
