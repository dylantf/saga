//! Operations that take a callback (`effect Twice {..r}`). A callback runs
//! where its operation is handled: the arm calls it, so what its row `..r`
//! holds is performed by the `with` handling the effect, and reaches the
//! handlers around that `with`. A row says so by naming it after the effect
//! (`Twice {Ask}`). See "Operations that carry a callback" in
//! `docs/effect-implementation.md`.

use super::effect_family_tests::{accepted, rejected};

const TWICE: &str = "
effect Twice {..r} { fun twice : (Unit -> Int needs {..r}) -> Int }
effect Ask { fun ask : Unit -> Int }
effect Log { fun log : String -> Unit }

handler outer for Twice {
  twice f = resume (f ())
}
";

fn twice(src: &str) -> String {
    format!("{TWICE}\n{src}")
}

#[test]
fn a_function_names_what_its_callbacks_perform() {
    accepted(&twice(
        "fun body : Unit -> Int needs {Twice {Ask}}
body () = twice! (fun () -> ask! ())
",
    ));
    rejected(
        &twice(
            "fun body : Unit -> Int needs {Twice, Ask}
body () = twice! (fun () -> ask! ())
",
        ),
        &["passes callbacks that perform {Ask}", "write `Twice {Ask}`"],
    );
}

#[test]
fn a_with_between_the_operation_and_its_handler_cannot_serve_the_callback() {
    // Handled around `outer`: the callback runs in `outer`'s arm.
    accepted(&twice(
        "fun body : Unit -> Int needs {Twice {Ask}}
body () = twice! (fun () -> ask! ())

fun run : Unit -> Int
run () = (body () with outer) with { ask () = resume 5 }
",
    ));
    // Handled inside `outer`: nothing serves the callback's `Ask` (it was a
    // runtime crash when callbacks ran where the operation was performed).
    rejected(
        &twice(
            "fun body : Unit -> Int needs {Twice {Ask}}
body () = twice! (fun () -> ask! ())

fun run : Unit -> Int
run () = (body () with { ask () = resume 5 }) with outer
",
        ),
        &["Ask"],
    );
}

#[test]
fn callbacks_of_one_effect_join_their_rows() {
    let src = "fun body : Unit -> Int needs {Twice {Ask, Log}}
body () = {
  let a = twice! (fun () -> ask! ())
  let b = twice! (fun () -> {
    log! \"x\"
    1
  })
  a + b
}
";
    accepted(&twice(src));
    rejected(
        &twice(&src.replace("Twice {Ask, Log}", "Twice {Ask}")),
        &[
            "passes callbacks that perform {Log}",
            "write `Twice {Ask, Log}`",
        ],
    );
}

#[test]
fn a_wrapper_forwards_its_callers_row_to_the_operation() {
    accepted(&twice(
        "fun wrap : (Unit -> Int needs {..r}) -> Int needs {Twice {..r}}
wrap f = twice! f

fun run : Unit -> Int
run () = (wrap (fun () -> ask! ()) with outer) with { ask () = resume 5 }
",
    ));
    rejected(
        &twice(
            "fun wrap : (Unit -> Int needs {..r}) -> Int needs {Twice}
wrap f = twice! f
",
        ),
        &["does not forward it"],
    );
}

#[test]
fn a_handler_value_serves_any_callback_row() {
    accepted(&twice(
        "fun install : Handler Twice -> Int needs {Ask}
install h = twice! (fun () -> ask! ()) with h

fun run : Unit -> Int
run () = install outer with { ask () = resume 5 }
",
    ));
}

#[test]
fn an_inline_arm_charges_only_the_callbacks_it_runs() {
    // The arm never calls the callback.
    accepted(&twice(
        "fun run : Unit -> Int
run () = twice! (fun () -> ask! ()) with { twice _ = 0 }
",
    ));
}

#[test]
fn a_callback_that_calls_its_own_function_is_rejected() {
    rejected(
        &twice(
            "fun loop : Int -> Int needs {Twice}
loop n = if n == 0 then 0 else twice! (fun () -> loop (n - 1))
",
        ),
        &["perform `Twice` itself", "each further level"],
    );
}

#[test]
fn an_operation_declares_its_callback_row_on_the_effect() {
    rejected(
        "effect Old { fun old : (Unit -> Int needs {..r}) -> Int needs {..r} }",
        &["has an open effect row of its own", "effect Old {..r}"],
    );
    rejected(
        "effect Listed {..r} { fun listed : (Unit -> Int needs {..r}) -> Int needs {..r} }",
        &["lists the callback row `..r` in its `needs`"],
    );
}

#[test]
fn only_an_effect_with_a_callback_row_takes_one() {
    rejected(
        "effect Ask { fun ask : Unit -> Int }
fun f : Unit -> Int needs {Ask {Ask}}
f () = ask! ()
",
        &["`Ask` has no callback row"],
    );
}

#[test]
fn a_callback_runs_with_what_the_arm_provides() {
    // `Ask` is named by the callback's type, so the arm provides it; the
    // rest of the row reaches the handlers around the `with`.
    accepted(
        "
effect Scoped {..r} { fun scoped : (Unit -> Int needs {Ask, ..r}) -> Int }
effect Ask { fun ask : Unit -> Int }
effect Log { fun log : String -> Unit }

handler gives_ask for Scoped {
  scoped f = resume (f () with { ask () = resume 7 })
}

fun body : Unit -> Int needs {Scoped {Log}}
body () = scoped! (fun () -> {
  log! \"x\"
  ask! ()
})

fun run : Unit -> Int
run () = (body () with gives_ask) with { log _ = resume () }
",
    );
}
