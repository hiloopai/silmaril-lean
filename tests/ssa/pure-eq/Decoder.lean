module

meta import Silmaril.SSA.PureEq.Json.Defs
meta import Lean.Elab.Command

/-! # Malformed wire data must fail before reification -/

open Silmaril.SSA.PureEq

run_cmd do
  let text ← IO.FS.readFile "examples/ssa/pure-eq/optimize.json"
  unless (decode text).isOk do throwError "expected a valid starting fixture"
  let changes := [
    ("pure-eq.v1", "pure-eq.v2"),
    ("\"width\": 8", "\"width\": 8, \"width\": 8"),
    ("\"width\": 8", "\"width\": 8, \"trusted\": true"),
    ("\"width\": 8", "\"width\": 1e999999"),
    ("\"slot\": 1", "\"slot\": -1"),
    ("\"x\": 1", "\"x\": 1, \"y\": 1"),
    ("\"reverse\": false", "\"reverse\": 0"),
    ("\"unary\": {", "\"call\": {"),
    ("\"add\": {", "\"load\": {"),
    ("\"binary\": {", "\"branch\": {"),
    ("\"zero\"", "\"poison\"")]
  for (old, new) in changes do
    if (decode (text.replace old new)).isOk then throwError "accepted change to {new}"
  if (decode (text ++ String.ofList (List.replicate 65536 ' '))).isOk then
    throwError "accepted oversized document"
