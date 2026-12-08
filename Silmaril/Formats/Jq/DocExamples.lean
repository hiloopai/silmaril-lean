module

import Silmaril.Formats.Jq.Thms
meta import Silmaril.Formats.Jq.Defs

/-! # Runnable examples for `docs/formats/json/jq-query.md`

Checked under `lake build --wfail +Silmaril.Formats.Jq.DocExamples`.
-/

namespace Silmaril.Formats.Jq.DocExamples

open Silmaril.Formats.Jq

private def jNum (n : Int) : Lean.Json := Lean.Json.num (Lean.JsonNumber.fromInt n)
private def jArr (xs : List Lean.Json) : Lean.Json := Lean.Json.arr xs.toArray
private def jObj (kvs : List (String × Lean.Json)) : Lean.Json := Lean.Json.mkObj kvs

/-! ## 1. `parse` / `compile` / `eval` / `run` pipeline (`Lean.Json`) -/

private def sample : Lean.Json :=
  jObj [("items", jArr [jNum 1, jNum 2, jNum 3, jNum 4])]

#guard match compile ".items[] | select(. > 2)" with
  | .ok prog => runCompiled prog sample == Outcome.ok [jNum 3, jNum 4]
  | .error _ => false

#guard match run ".items | map(. * 10)" sample with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 20, jNum 30, jNum 40]]
  | .error _ => false

-- External `$var` bindings via `Env`:
#guard match run "\"hi \" + $who" (.null : Lean.Json) { bindings := [("who", .str "silmaril")] } with
  | .ok out => out == Outcome.ok [.str "hi silmaril"]
  | .error _ => false

/-! ## 2. Ordered results and error preservation (`Outcome`, `?`, `try ... catch`) -/

-- Outputs emitted before a runtime error are preserved alongside `error?`.
#guard match run "1, error(\"boom\"), 2" (.null : Lean.Json) with
  | .ok { outputs := xs, error? := some (.userError "boom") } => xs == [jNum 1]
  | _ => false

-- `?` suppresses the error while keeping prior outputs; `try ... catch` handles the error message.
#guard match run "[try (1, error(\"boom\")) catch .]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, .str "boom"]]
  | .error _ => false

/-! ## 3. Direct AST constructors (`Expr`) -/

private def gtTwo : Expr :=
  .pipe (.iter .identity false)
    (.select (.binOp .gt .identity (.lit (.number (Num.ofNat 2)))))

#guard eval Env.empty gtTwo (jArr [jNum 1, jNum 3, jNum 2, jNum 5]) ==
  Outcome.ok [jNum 3, jNum 5]

/-! ## 4. `Silmaril.Formats.Json.Tree.Rfc` carrier (insertion-order `keys_unsorted`) -/

private def rfcDoc : Silmaril.Formats.Json.Tree.Rfc :=
  JsonCarrier.mkObject
    [ ("b", JsonCarrier.mkNumber (Num.ofNat 1)),
      ("a", JsonCarrier.mkNumber (Num.ofNat 2)) ]

#guard match run "[keys, keys_unsorted]" rfcDoc with
  | .ok { outputs := [out], error? := none } =>
    eqVal out
      (JsonCarrier.mkArray
        [ JsonCarrier.mkArray [JsonCarrier.mkString "a", JsonCarrier.mkString "b"],
          JsonCarrier.mkArray [JsonCarrier.mkString "b", JsonCarrier.mkString "a"] ])
  | _ => false

/-! ## 5. Exact decimal policy (`Num`) and explicit unsupported-syntax rejection -/

-- Exact finite decimal arithmetic (no IEEE-754 float64 rounding error on `0.1 + 0.2 == 0.3`).
#guard match run "0.1 + 0.2 == 0.3" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [.bool true]
  | .error _ => false

-- Unsupported `jq` 1.8.1 constructs fail explicitly with `ParseError.unsupported`.
#guard match parse "def f: .; f" with
  | .error (.unsupported "function definition (def)") => true
  | _ => false
#guard match parse ".a |= . + 1" with
  | .error (.unsupported "update/assignment operator (|=)") => true
  | _ => false
#guard match parse ".." with
  | .error (.unsupported "recursive descent (..)") => true
  | _ => false
#guard match parse "1 / 2" with
  | .error (.unsupported "division operator (/)") => true
  | _ => false

end Silmaril.Formats.Jq.DocExamples
