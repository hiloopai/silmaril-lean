module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs
meta import Silmaril.Wasm.Binary.Core.Readback.Thms

/-! # Statement checks and samples for the plain memory's bytes

* The headline statements at a symbolic memory type.
* Their instances at the boundary memory types `i32 [65536, 65536]`, `i64 [0, 2^48]` and `i32 [0]`,
  with `mt.Valid` decided.
* Evaluated checks (`#guard`):
  - the exact production bytes of `i32 [1, 2]` and `i64 [3]`;
  - the decoder reads them back, compared with `memPlainMod mt` on its memories and on its
    other sections being empty;
  - the encoder rejects `i32` limits that do not fit in `u32` (the `i32` encoding's own check).

  These are evaluated, not proved; the converse of the theorems is not claimed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytesTests

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

/-! ## Statement checks -/

example (mt : MemoryType) (hv : mt.Valid) :
    encodeModule? (memPlainMod mt) = .ok (header ++ memSec mt) :=
  encodeModule_memPlain mt hv

example (mt : MemoryType) (hv : mt.Valid) :
    ∃ bs, encodeModule? (memPlainMod mt) = .ok bs ∧
      Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (memPlainMod mt) :=
  encode_decode_memPlain mt hv

/-! ## Boundary instances -/

def i32Max : MemoryType := ⟨.i32, ⟨65536, some 65536⟩⟩
def i64Max : MemoryType := ⟨.i64, ⟨0, some ⟨2 ^ 48, by decide⟩⟩⟩

example := encode_decode_memPlain i32Max (by decide)
example := encode_decode_memPlain i64Max (by decide)
example := encode_decode_memPlain ⟨.i32, ⟨0, none⟩⟩ (by decide)

/-! ## Evaluated checks -/

#guard encodeModule? (memPlainMod ⟨.i32, ⟨1, some 2⟩⟩) ==
  .ok (header ++ [0x05, 0x04, 0x01, 0x01, 0x01, 0x02])
#guard encodeModule? (memPlainMod ⟨.i64, ⟨3, none⟩⟩) ==
  .ok (header ++ [0x05, 0x03, 0x01, 0x04, 0x03])
#guard encodeModule? (memPlainMod ⟨.i32, ⟨1, some 2⟩⟩) ==
  .ok (header ++ memSec ⟨.i32, ⟨1, some 2⟩⟩)

/-- The decoder reads the bytes back to exactly one memory `mt` and no other section. -/
meta def decodesTo (mt : MemoryType) : Bool :=
  match Binary.Core.Decode.decodeModule ⟨(header ++ memSec mt).toArray⟩ with
  | .ok m => decide (m.memories = [mt]) && m.types.isEmpty && m.imports.isEmpty &&
      m.funcs.isEmpty && m.tables.isEmpty && m.globals.isEmpty && m.exports.isEmpty &&
      m.start.isNone && m.elems.isEmpty && m.data.isEmpty && m.tags.isEmpty
  | .error _ => false

#guard decodesTo ⟨.i32, ⟨1, some 2⟩⟩
#guard decodesTo ⟨.i64, ⟨0, some ⟨2 ^ 48, by decide⟩⟩⟩
#guard decodesTo ⟨.i32, ⟨65536, none⟩⟩

-- The encoder's `u32` check rejects `i32` limits of `2^32` or more.
#guard match encodeModule? (memPlainMod ⟨.i32, ⟨⟨2 ^ 32, by decide⟩, none⟩⟩) with
  | .ok _ => false
  | .error _ => true

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytesTests
