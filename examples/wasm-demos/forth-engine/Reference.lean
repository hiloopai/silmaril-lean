module

import Lean.Data.Json
import Silmaril.Wasm.Execution.ForthEngine.Machine.Defs
meta import Lean.Data.Json
meta import Silmaril.Wasm.Execution.ForthEngine.Machine.Defs

/-! Observations from the independent list machine for the Node acceptance tests. -/

open Silmaril.Wasm.Execution.ForthEngine
open Lean (Json toJson)

private def bounds : Bounds := ⟨4, 3, 2⟩

private def stacks : List (List Cell) :=
  [[], [0], [17], [0, 5], [-1, 0x80000000], [3, -19], [0x80000000, -1], [3, 5, 7]]

private def slices := [0, 1, 1, 3, 5]

private def fixture (op imm : Cell) (stack : List Cell) : Json := Id.run do
  let code := [(op, imm), (Op.halt.tag, 0), (Op.lit.tag, 11), (Op.ret.tag, 0)]
  let mut s : Machine.State := { code, data := stack }
  let mut observations := #[]
  for fuel in slices do
    let (t, status) := Machine.run bounds {} fuel s
    s := t
    observations := observations.push (Json.arr #[
      toJson status.code.toInt, toJson t.pc.toNat, toJson (t.data.map BitVec.toInt)])
  return Json.mkObj [
    ("code", toJson (code.map fun (tag, x) => (tag.toNat, x.toNat))),
    ("stack", toJson (stack.map BitVec.toNat)), ("expected", toJson observations)]

public def main : IO Unit := do
  let mut tests := #[]
  for op in Op.all.map Op.tag ++ [0xffffffff] do
    for imm in [0, 2, 4, 0xffffffff] do
      for stack in stacks do
        tests := tests.push (fixture op imm stack)
  let b := Json.mkObj [("code", toJson bounds.code.toNat),
    ("data", toJson bounds.data.toNat), ("returns", toJson bounds.returns.toNat)]
  IO.println (Json.mkObj [("bounds", b), ("slices", toJson slices), ("cases", toJson tests)]).compress
