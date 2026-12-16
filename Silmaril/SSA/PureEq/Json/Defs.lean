module

public import Silmaril.SSA.PureEq.Defs
public import Lean.Data.Json

/-! # Data-only JSON input for pure SSA equality replay -/

public section

namespace Silmaril.SSA.PureEq

open Lean

deriving instance FromJson, ToJson for Signature, Node, Reason, Step, Claim, Certificate

/-- Untrusted producer diagnostics. None of these counts enters the proof. -/
structure Search where
  attempts : Nat
  hits : Nat
  iterations : Nat
  ruleSearches : Nat
  applications : Nat
  deriving FromJson, ToJson

structure Document where
  format : String
  search : Search
  certificate : Certificate
  deriving FromJson, ToJson

/-- Bound nesting and numeric tokens before parsing. V1 uses unescaped strings
and unsigned decimal integers. The JSON parser checks the actual grammar. -/
private def preflight (text : String) : Except String Unit := do
  if text.utf8ByteSize > 65536 then throw "document too large"
  let mut quoted := false
  let mut depth := 0
  let mut digits := 0
  for c in text.toList do
    if c == '\\' then throw "escaped strings unsupported"
    if c == '"' then quoted := !quoted
    if quoted then continue
    if c == '[' || c == '{' then depth := depth + 1
    if depth > 16 then throw "document too deep"
    if c == ']' || c == '}' then depth := depth - 1
    if c == '-' || c == '.' || (digits > 0 && (c == 'e' || c == 'E')) then
      throw "expected unsigned decimal integers"
    digits := if c.isDigit then digits + 1 else 0
    if digits > 6 then throw "integer too large"

/-- Check the version and reject unknown fields, including inside tagged variants. -/
def decode (text : String) : Except String Document := do
  preflight text
  let j ← Json.parse text
  let d : Document ← fromJson? j
  if d.format != "silmaril.ssa.pure-eq.v1" then throw "unsupported format"
  if toJson d != j then throw "unexpected certificate fields"
  if d.certificate.nodes.length > 64 || d.certificate.steps.length > 128 then
    throw "certificate too large"
  if d.certificate.premises.length > 32 then throw "too many premises"
  let sig := d.certificate.signature
  let names := sig.inputs ++ sig.unary ++ sig.binary
  if names.length > 32 || names.any (·.utf8ByteSize > 32) then throw "bindings too large"
  for step in d.certificate.steps do
    match step.reason with
    | .cong children => if children.length > 2 then throw "too many children"
    | .law rule lemma _ =>
      if rule.utf8ByteSize > 32 || lemma.utf8ByteSize > 32 then throw "law ID too long"
    | _ => pure ()
  return d

end Silmaril.SSA.PureEq
