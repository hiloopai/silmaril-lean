module

import Lean

namespace DaslProducer

public inductive PacketKind where
  | data
  | control

@[expose] public def packetMode (word : Nat) : Nat := word % 8

public theorem packetMode_example : packetMode 13 = 5 := rfl

open Lean Meta Elab Command

private meta def exportDecl (name : Name) : TermElabM Json := do
  let info ← getConstInfo name
  let (kind, value) : String × Option Expr ← match info with
    | .inductInfo _ => pure ("inductive", none)
    | .defnInfo d => pure ("definition", some d.value)
    | .thmInfo _ => pure ("theorem", none)
    | _ => throwError "unsupported declaration {name}"
  let typeText := (← ppExpr info.type).pretty
  let valueText ← value.mapM fun expr => return (← ppExpr expr).pretty
  let constants := (info.type.getUsedConstants.map Name.toString).qsort (· < ·)
  return Json.mkObj [
    ("row", toJson "declaration"), ("kind", toJson kind), ("name", toJson name.toString),
    ("type", toJson typeText), ("typeConstants", toJson constants), ("value", toJson valueText)]

run_cmd do
  let rows ← liftTermElabM <| [``PacketKind, ``packetMode, ``packetMode_example].mapM exportDecl
  liftIO <| IO.println (Json.mkObj [
    ("row", toJson "header"), ("schema", toJson "silmaril.dasl-producers.lean-ndjson/1"),
    ("version", toJson Lean.versionString), ("commit", toJson Lean.githash)]).compress
  for row in rows do
    liftIO <| IO.println row.compress

end DaslProducer
