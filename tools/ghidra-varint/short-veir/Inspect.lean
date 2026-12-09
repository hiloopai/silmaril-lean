module

import all Veir.Input
import all ShortVeir.Emitted

open ShortVeir

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an MLIR file")
  let (ctx,fn,_) ← IO.ofExcept (← (Veir.Input.parseSourceFile (some path)
    (allowUnregisteredDialect := false) (verifyAfterParse := true)).run)
  unless Bound ctx.raw fn emitted do throw (IO.userError "codec graph mismatch")
  for b in emitted.blocks do
    IO.println (Lean.toJson (b.ptr.id :: b.ops.map (fun o => o.ptr.id))).compress
