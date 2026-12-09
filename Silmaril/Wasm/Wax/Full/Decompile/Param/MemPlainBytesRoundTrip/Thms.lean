module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTrip.Thms

@[expose] public section

/-! # One plain defined memory: the byte round trip on the encoder's own bytes

This composes `MemPlainRoundTrip.bytesClosed_memPlain` (the pipeline closure) with
`MemPlainBytes` (encoder success and the decoder witness) through
`RoundTrip.bytesClosed_encoded`. For every Core memory type `mt` with `mt.Valid`:

* **Every accepted encoding** (`bytesClosed_encoded_memPlain`): production `encodeModule?` writes
  exactly `header ++ memSec mt`. Every byte string `b` the decoder accepts as `memPlainMod mt`
  then goes through production `decompileBytes`, render, `parseString` and `compileCore` back to
  `memPlainMod mt`. Re-encoding gives exactly `header ++ memSec mt`, and
  `canonical? b = some (header ++ memSec mt)`. If the decoder accepts a non-canonical encoding,
  it is normalized to the canonical form instead of reproduced byte for byte.
* **The encoder's own bytes** (`bytes_roundTrip_memPlain`): the same, at the witness
  `b = header ++ memSec mt`. Decoding, decompiling, rendering, parsing, compiling and re-encoding
  gives back exactly those bytes.

The only premise is `mt.Valid`. There is no fuel premise and no `Elab`/`Lower` dispatch cap.

**Not covered here.** Each stays open; none is claimed:
* the converse: rejection of `memPlainMod mt` when `mt` is not valid;
* exported or imported memories, data segments, memory instructions, shared memories and
  custom page sizes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe Silmaril.Wasm.Wax.Full

/-- **Every accepted encoding** goes through the production pipeline and re-encodes to the
encoder's bytes, which are its canonical form. -/
theorem bytesClosed_encoded_memPlain (mt : MemoryType) (hv : mt.Valid) :
    encodeModule? (memPlainMod mt) = .ok (header ++ memSec mt) ∧
      ∀ b : ByteArray, Binary.Core.Decode.decodeModule b = .ok (memPlainMod mt) →
        ∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ RoundTrip.compileCore p = .ok (memPlainMod mt) ∧
          (RoundTrip.compileCore p >>= encodeModule?) = .ok (header ++ memSec mt) ∧
          Binary.Core.canonical? b = some (header ++ memSec mt) :=
  ⟨encodeModule_memPlain mt hv, fun _ hb =>
    RoundTrip.bytesClosed_encoded (bytesClosed_memPlain mt hv) hb (encodeModule_memPlain mt hv)⟩

/-- **The byte round trip on the encoder's own bytes.** -/
theorem bytes_roundTrip_memPlain (mt : MemoryType) (hv : mt.Valid) :
    encodeModule? (memPlainMod mt) = .ok (header ++ memSec mt) ∧
      Binary.Core.Decode.decodeModule ⟨(header ++ memSec mt).toArray⟩ = .ok (memPlainMod mt) ∧
      ∃ d s p, Convert.decompileBytes ⟨(header ++ memSec mt).toArray⟩ = .ok d ∧
        Render.render d = .ok s ∧ parseString s = .ok p ∧
        RoundTrip.compileCore p = .ok (memPlainMod mt) ∧
        (RoundTrip.compileCore p >>= encodeModule?) = .ok (header ++ memSec mt) :=
  let ⟨d, s, p, h1, h2, h3, h4, h5, _⟩ :=
    (bytesClosed_encoded_memPlain mt hv).2 _ (decode_memPlain mt hv)
  ⟨encodeModule_memPlain mt hv, decode_memPlain mt hv, d, s, p, h1, h2, h3, h4, h5⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
