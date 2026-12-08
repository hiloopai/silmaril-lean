module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs
public import Silmaril.Wasm.Validation.Types
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemPlainBytes

@[expose] public section

/-! # One plain defined memory: production encoder success and decoding of the same bytes

For every Core memory type `mt` with `mt.Valid` (Core's `Mem_ok`), and `memPlainMod mt` the
module with that one defined memory and nothing else. Three separate kinds of claim are made,
each named as such:

* **Encoder success, exact bytes** (`encodeModule_memPlain`): production
  `encodeModule? (memPlainMod mt)` succeeds and returns exactly `header ++ memSec mt`.
  `encodeModule_memPlain_ok` is the bare success form.
* **A decoder-accepted witness** (`decode_memPlain`): production `decodeModule` of the bytes
  `header ++ memSec mt` returns `memPlainMod mt`.
* **Same-witness agreement** (`encode_decode_memPlain`): the production encoder's own output is
  that decoder-accepted witness. Encoder and decoder agree on one byte string, not merely each on
  some string.

The only premise is `mt.Valid`. It is sufficient, not necessary: it discharges the encoder's
`u32` check on `i32` limits (it bounds them by `2^16`), but the encoder itself does not require
validity, and nothing here says it rejects invalid memory types. No result here has a fuel
argument or premise.

**Not covered here.** Each of the following stays open; none is claimed:
* the positive byte round trip of the production decompile pipeline on these bytes (decode, then
  decompile, render, parse, compile, then re-encode to the same bytes). It needs
  `MemPlainRoundTrip.bytesClosed_memPlain`, which is in a separate PR;
* the converse: that the encoder or the decoder rejects `memPlainMod mt` when `mt` is not valid;
* exported or imported memories, data segments, memory instructions, shared memories and
  custom page sizes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

/-- **Encoder success, exact bytes.** -/
theorem encodeModule_memPlain (mt : MemoryType) (hv : mt.Valid) :
    encodeModule? (memPlainMod mt) = .ok (header ++ memSec mt) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.encodeModule_memPlain mt hv

/-- **Encoder success.** -/
theorem encodeModule_memPlain_ok (mt : MemoryType) (hv : mt.Valid) :
    ∃ bs, encodeModule? (memPlainMod mt) = .ok bs :=
  ⟨_, encodeModule_memPlain mt hv⟩

/-- **A decoder-accepted witness**: the decoder reads `header ++ memSec mt` as `memPlainMod mt`. -/
theorem decode_memPlain (mt : MemoryType) (hv : mt.Valid) :
    Binary.Core.Decode.decodeModule ⟨(header ++ memSec mt).toArray⟩ = .ok (memPlainMod mt) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.decode_memPlain mt hv

/-- **Same-witness agreement**: the encoder's output is decoded back to the module. -/
theorem encode_decode_memPlain (mt : MemoryType) (hv : mt.Valid) :
    ∃ bs, encodeModule? (memPlainMod mt) = .ok bs ∧
      Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (memPlainMod mt) :=
  ⟨_, encodeModule_memPlain mt hv, decode_memPlain mt hv⟩

/-- A `u64` has at most ten LEB128 bytes. -/
theorem encU_length_le_ten {n : Nat} (h : n < 2 ^ 64) : (encU n).length ≤ 10 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.encU_length_le_ten h

/-- Under `mt.Valid`, production `encMemory` writes `memBytes mt`. -/
theorem encMemory_memBytes (mt : MemoryType) (hv : mt.Valid) : encMemory mt = .ok (memBytes mt) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.encMemory_eq mt hv

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
