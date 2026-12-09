module

import Runner
import Veir.Input
import Veir.Panic
import Lean.Data.Json

open Veir GhidraReplay
open Lean (Json toJson)

private structure Case where
  pc : Nat
  fuel : Nat
  regs : Array Nat
  deriving Lean.FromJson

private abbrev Labels := Array (Nat × BlockPtr)

/-- VeIR preserves block order. Zip the instruction PCs with the parsed
function's linked block list and reject a shape mismatch. -/
private def labelsFor (ctx : WfIRContext OpCode) (fn : OperationPtr) (pcs : Array Nat) :
    Except String Labels := do
  unless fn.getOpType! ctx.raw == .func .func do throw "expected func.func"
  let mut b := (fn.getRegion! ctx.raw 0).getFirstBlock! ctx.raw
  let mut labels := #[]
  for pc in pcs do
    let some ptr := b | throw s!"missing block for PC {pc}"
    labels := labels.push (pc, ptr)
    b := ptr.getNextBlock! ctx.raw
  if b.isSome then throw "unexpected extra block"
  return labels

private def decode (widths : Array Nat) (labels : Labels)
    (step : BlockPtr × Array RuntimeValue) : Except String (Array Nat) := do
  let (block, registers) := step
  let some (pc, _) := labels.find? (·.2 == block) | throw "unknown block in trace"
  unless widths.size == registers.size do throw s!"PC {pc} returned wrong register count"
  let mut row := #[pc]
  for w in widths, x in registers do
    let .int w' (.val v) := x | throw s!"PC {pc} produced a poison or non-integer value"
    unless w == w' do throw s!"PC {pc} produced i{w'} where i{w} was expected"
    row := row.push v.toNat
  return row

private def diagnostic (source : Input.SourceInfo) (op : Option OperationPtr)
    (msg : String) : String :=
  (op.map (fun p => source.formatAt p "error" msg)).getD msg

private def replay (ctx : WfIRContext OpCode) (source : Input.SourceInfo)
    (labels : Labels) (widths : Array Nat) (c : Case) : Except String Json := do
  let some (_, ptr) := labels.find? (·.1 == c.pc) | throw s!"invalid entry {c.pc}"
  unless widths.size == c.regs.size do throw "wrong register count"
  let mut args := #[]
  for w in widths, x in c.regs do
    unless x < 2^w do throw s!"argument {x} out of range for i{w}"
    args := args.push (RuntimeValue.int w (.val (BitVec.ofNat w x)))
  if h : ptr.InBounds ctx.raw then
    match run c.fuel ptr args (.empty ctx) h with
    | .ok (trace, result) =>
      let rows ← trace.mapM (decode widths labels)
      let status := if result.isSome then "ok" else "exhausted"
      return Json.mkObj [("status", toJson status), ("trace", toJson rows)]
    | .ub op => throw (diagnostic source op "VeIR undefined behavior")
    | .fail op => throw (diagnostic source op "VeIR interpreter failure")
  else throw "invalid block pointer"

public def main (args : List String) : IO Unit := do
  enableExitOnPanic
  let [input, mlir] := args | throw (IO.userError "expected cases.json and program.mlir")
  let (ctx, fn, source) ← IO.ofExcept (← Input.parseSourceFile (some mlir)
    (allowUnregisteredDialect := false) (verifyAfterParse := true))
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile input))
  let regs ← IO.ofExcept (cfg.getObjValAs? (Array (String × Nat)) "regs")
  let widths := regs.map (8 * ·.2)
  let blocks ← IO.ofExcept (cfg.getObjValAs? (Array Json) "blocks")
  let pcs ← IO.ofExcept (blocks.mapM (·.getObjValAs? Nat "pc"))
  let labels ← IO.ofExcept (labelsFor ctx fn pcs)
  let cases ← IO.ofExcept (cfg.getObjValAs? (Array Case) "cases")
  for c in cases do
    IO.println (← IO.ofExcept (replay ctx source labels widths c)).compress
