module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

/-! # The bytes of one plain defined memory

`memBytes mt` is the production encoding of the memory type `mt`: the limits flag (`0x00`/`0x01`
for `i32` without/with a maximum, `0x04`/`0x05` for `i64`), then the minimum and the optional
maximum as unsigned LEB128 (`encU`). `memSec mt` is the memory section of `memPlainMod mt`:
id `5`, the body length as LEB128, and the body, which is the count `1` followed by
`memBytes mt`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

/-- The encoding of a memory type: limits flag, minimum, optional maximum. -/
def memBytes (mt : MemoryType) : List UInt8 :=
  match mt.address, mt.limits.max with
  | .i32, none => [0x00] ++ encU mt.limits.min.val
  | .i32, some hi => [0x01] ++ encU mt.limits.min.val ++ encU hi.val
  | .i64, none => [0x04] ++ encU mt.limits.min.val
  | .i64, some hi => [0x05] ++ encU mt.limits.min.val ++ encU hi.val

/-- The memory section of `memPlainMod mt`. -/
def memSec (mt : MemoryType) : List UInt8 :=
  [5] ++ encU ([0x01] ++ memBytes mt).length ++ ([0x01] ++ memBytes mt)

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
