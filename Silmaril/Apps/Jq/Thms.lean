module

public import Silmaril.Apps.Jq.Defs
public import Silmaril.Cli.Jq.JsonCodec.Thms

/-!
# Concrete `jq` 1.8.1 CLI-to-Query Bridge: laws and institution transfers

PROVED (standard axioms):

* **Bridge policy & translation laws**:
  - `queryEngine_runFilterStream_none`: `input`/`inputs` pull stays disabled in the general
    bridge until query-language `input`/`inputs` semantics land.
  - `toFilterOutcome_outputs`, `toFilterOutcome_term_ok`, `toFilterOutcome_term_err`:
    output prefix before any runtime error is preserved verbatim and errors map to
    `.runtimeError e.render`.
  - `envOfBindings_args`: `$ARGS` always resolves to `argsObject b` (matching `jq` 1.8.1
    `main.c` lines 604–607).
  - `compileFilter_error`: parse/compile failures in `Silmaril.Formats.Jq.compile` map to
    `.error` (yielding CLI exit `3`).
* **CLI institution level transfers**: `spec_le_lift_cmd`, `spec_le_lift_stdin`.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Apps.Jq

open Silmaril.Cli
open Silmaril.Cli.Jq
open Silmaril.Cli.Jq.JsonCodec
open Silmaril.Cli.Institution (Level)

theorem queryEngine_runFilterStream_none (cfg : String) :
    (queryEngine cfg).runFilterStream = none := rfl

theorem backend_runFilterStream_none (cfg : String) :
    (backend cfg).runFilterStream = none := rfl

theorem toFilterOutcome_outputs (o : Silmaril.Formats.Jq.Outcome Lean.Json) :
    (toFilterOutcome o).outputs = o.outputs := rfl

theorem toFilterOutcome_term_ok (o : Silmaril.Formats.Jq.Outcome Lean.Json)
    (h : o.error? = none) :
    (toFilterOutcome o).term = .done := by
  simp [toFilterOutcome, h]

theorem toFilterOutcome_term_err (o : Silmaril.Formats.Jq.Outcome Lean.Json)
    (e : Silmaril.Formats.Jq.EvalError) (h : o.error? = some e) :
    (toFilterOutcome o).term = .runtimeError e.render := by
  simp [toFilterOutcome, h]

theorem envOfBindings_args (cfg : String) (b : EnvBindings Lean.Json) :
    (envOfBindings cfg b).lookup? "ARGS" = some (argsObject b) := rfl

theorem compileFilter_error (cfg src : String) (b : EnvBindings Lean.Json) (libs : List String)
    (err : Silmaril.Formats.Jq.ParseError)
    (h : Silmaril.Formats.Jq.compile src = .error err) :
    compileFilter cfg src b libs = .error (err.render ++ "\n") := by
  simp [compileFilter, h]

theorem spec_le_lift_cmd (tty : TtyCtx) (conv : PathConv) (cfg : String := "") :
    spec tty conv Dom.all cfg ≤ Level.lift (cmd tty cfg) :=
  mkBackend_spec_le_lift_cmd (queryEngine cfg) tty conv

theorem spec_le_lift_stdin (tty : TtyCtx) (conv : PathConv) (cfg : String := "") :
    spec tty conv Dom.stdin cfg ≤ Level.lift (stdin tty cfg) :=
  mkBackend_spec_le_lift_stdin (queryEngine cfg) tty conv

end Silmaril.Apps.Jq
