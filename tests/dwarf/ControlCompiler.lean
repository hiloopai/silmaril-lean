module

import Silmaril.Dwarf.Location.Control.Defs
meta import Silmaril.Dwarf.Location.Control.Defs

/-! Exercise simple optimized local expressions on a stripped process's register snapshot. -/

open Silmaril.Dwarf.Location

private def number (x : String) : IO Nat := do
  let some n := x.toNat? | throw (IO.userError "expected unsigned decimal")
  return n

private def octet (x : String) : IO UInt8 := do
  let n ← number x
  if n ≥ 256 then throw (IO.userError "operand is not a byte")
  return UInt8.ofNat n

private def result {α : Type} (name : String) : Except Control.Error α → IO α
  | .error err => throw (IO.userError s!"{name} failed with {reprStr err}")
  | .ok x => pure x

private def firstBranch (p : Control.Checked) (m : Machine) :
    Nat → Control.State → Option Bool
  | 0, _ => none
  | fuel + 1, state => do
    let i ← p.val.fetch state.ip
    match i.op with
    | .bra _ => return (← state.stack.head?) != 0
    | _ => firstBranch p m fuel (← (Control.step p m none state).toOption)

public def main (args : List String) : IO Unit := do
  let version :: pc :: args := args | throw (IO.userError "expected version and PC")
  let v ← match version with
    | "4" => pure Version.v4
    | "5" => pure Version.v5
    | _ => throw (IO.userError "expected version 4 or 5")
  if args.length ≤ 16 then throw (IO.userError "expected registers and at least one local")
  let regs ← (args.take 16).mapM number
  let m : Machine :=
    { size := .double, pc := ← number pc, reg := fun r => regs[r]?, mem := fun _ => none }
  for localRow in args.drop 16 do
    let name :: expected :: bytes := localRow.splitOn ","
      | throw (IO.userError "expected local name, bit pattern and expression bytes")
    let ctx : Context := { version := v, size := m.size }
    let p ← result name (Control.decode ctx (← bytes.mapM octet))
    let e : Expected := ⟨64, ← number expected, some [⟨.value, 64, 0⟩]⟩
    unless ← result name (Control.check p m none 64 e) do
      throw (IO.userError s!"{name} differs from the source result")
    if ← result name (Control.check p m none 64 { e with value := e.value ^^^ 1 }) then
      throw (IO.userError s!"{name} accepted a changed bit")
    if name == "maximum" then
      let some taken := firstBranch p m 64 ⟨0, [], false⟩
        | throw (IO.userError "branch never reached")
      IO.println (if taken then "taken" else "fallthrough")
