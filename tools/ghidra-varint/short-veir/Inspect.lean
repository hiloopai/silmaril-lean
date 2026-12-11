module

import all Veir.Input
import all ShortVeir.Calls
meta import Veir.Interpreter.Basic
meta import ShortVeir.Calls

open ShortVeir Veir

private def identify (ctx : WfIRContext OpCode) (fn : OperationPtr) :
    Except String (PLift (Accepted ctx fn)) :=
  if cert : Bound ctx.raw fn emitted then .ok ⟨cert⟩ else .error "codec graph mismatch"

-- Exercise the upstream function on the very context that passed the comparison.
private def executeCase {ctx : WfIRContext OpCode} {fn : OperationPtr}
    (cert : Accepted ctx fn) (pc x count : Nat) (m : MemoryState) : IO MemoryState := do
  let .ok (u,vs) := invoke cert (inputs pc x) m | throw (IO.userError "execution failed")
  unless vs.size == 15 && vs.toList.all normal &&
      vs[0]? == some (word 64 0) && vs[1]? == some (word 64 count) do
    throw (IO.userError "unexpected return vector")
  return u

private def checkResult (m : MemoryState) (x : Nat) : IO Unit := do
  for i in [:8] do
    let a := m.byte (65568 + i.toUInt64)
    let v := m.byte (65664 + i.toUInt64)
    unless a.value == (x / 256^i).toUInt8 && a.poison == 0 &&
        v.value == 255 && v.poison == 0 do
      throw (IO.userError "incorrect or uninitialized result byte")


public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an MLIR file")
  let (ctx,fn,_) ← IO.ofExcept (← (Veir.Input.parseSourceFile (some path)
    (allowUnregisteredDialect := false) (verifyAfterParse := true)).run)
  let cert ← IO.ofExcept (identify ctx fn)
  let blank := paint { MemoryState.empty with objects } 65632 80 0
  let m := save (save blank 72 8 4096) 32 8 (2^64 - 1)
  for x in [0, 127, 128, 129, 16383] do
    let count := if x < 128 then 1 else 2
    let stored ← executeCase cert.down 192 x count m
    checkResult (← executeCase cert.down 272 0 count stored) x
  let overlong := save (save m 16 1 128) 17 1 0
  checkResult (← executeCase cert.down 272 0 2 overlong) 0
  for b in emitted.blocks do
    IO.println (Lean.toJson (b.ptr.id :: b.ops.map (fun o => o.ptr.id))).compress
