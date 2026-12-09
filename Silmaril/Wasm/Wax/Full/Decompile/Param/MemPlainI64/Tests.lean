module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs

/-! # Concrete source and byte round trips for one i64 literal -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64.Tests

open Silmaril.Wasm.Wax.Full

private def mems : List Wasm.MemoryType :=
  [⟨.i64, ⟨2, some 9⟩⟩, ⟨.i32, ⟨1, none⟩⟩, ⟨.i64, ⟨0, some 4⟩⟩]

example := encode mems (0x8000000000000000 : BitVec 64)
  (by simp [mems]; decide) (by cbv) (by cbv)

example := pipeline [] (0x7fffffffffffffff : BitVec 64) (by simp)

/-- The appended custom section is accepted; shifted source locations feed the real compiler. -/
private meta def cycle (ms : List Wasm.MemoryType) (b : BitVec 64) : Bool := (do
  let m := core ms b
  let bs ← (Wasm.Binaryen.Exe.encodeModule? m).toOption
  let input := ByteArray.mk (bs ++ [0, 2, 1, 0x78]).toArray
  let d ← (Convert.decompileBytes input).toOption
  let s ← (Render.render d).toOption
  let p ← (parseString ("\n\n" ++ s)).toOption
  let w ← (RoundTrip.compileCore p).toOption
  return p != d && relocModule Loc.dummy p == d && Bridge.moduleEq w m &&
    Wasm.Binary.Core.canonical? input == some bs &&
    (Wasm.Binaryen.Exe.encodeModule? w).toOption == some bs
  : Option Bool).getD false

#guard cycle mems 0x8000000000000000
#guard cycle mems 0x7fffffffffffffff
#guard cycle [] 0

-- Exact minimal wire shape: the type, function and code sections, with no memory section.
#guard (Wasm.Binaryen.Exe.encodeModule? (core [] 0)).toOption ==
  some [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 5, 1, 0x60, 0, 1, 0x7e,
    3, 2, 1, 0, 10, 6, 1, 4, 0, 0x42, 0, 0x0b]

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64.Tests
