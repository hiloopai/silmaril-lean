module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthDefs
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

/-! # Definitions for the byte direction of the declared-locals profile

* `numTypeByte v`: the one byte production `encValType` writes for the numeric type `v`.
* `dCode f`: the body of `dMod f` (`DFn.Defs`), i.e. each write's tree then `local.set k`, then
  the result read `local.get r`.
* `dFunc f`: the single function of `dMod f`, its locals written as `List.replicate`.
* `dBound f`: an upper bound on the encoded instruction bytes of `dCode f`. Each write `(k, a)`
  costs `instrBound a` for its tree plus at most six bytes for `local.set k` (`0x21`, then `k` as
  at most five LEB128 bytes). The result read `local.get r` costs at most six bytes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm

/-- The one-byte value-type code of a numeric type. -/
def numTypeByte : Silmaril.Wasm.NumType → UInt8
  | .int t => Binaryen.Exe.encIntType t
  | .float t => Binaryen.Exe.encFloatType t

/-- The function body of `dMod f`: the writes, then the result read. -/
def dCode (f : DFn) : List Silmaril.Wasm.Instr :=
  (f.ws.map fun w => (w.1.val, w.2.toX f.t)).flatMap xsetCode ++
    [.localGet ⟨Convert.idx f.r.val⟩]

/-- The single function of `dMod f`, with its locals as one run of `nl` values of type `t`. -/
def dFunc (f : DFn) : Silmaril.Wasm.Func :=
  Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ (List.replicate f.nl (.num (.int f.t))) (dCode f)

/-- Upper bound on the encoded instruction bytes of `dCode f`. -/
def dBound (f : DFn) : Nat :=
  (f.ws.map fun w => instrBound w.2 + 6).sum + 6

end Silmaril.Wasm.Wax.Full.Decompile.Param
