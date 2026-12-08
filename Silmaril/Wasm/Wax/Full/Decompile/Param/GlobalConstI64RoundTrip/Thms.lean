module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64RoundTrip

/-! # End-to-end round trips of the immutable `i64` global-read module

The `i64` companion of `GlobalConstRoundTrip`, for every `b : BitVec 64` (both signs, the signed
minimum included) and **with no premise**, in particular no fuel premise. It composes the
production stages proved in `GlobalConstI64` (decompile, encoder, render, lex, parse, located
prefix) and `GlobalConstI64Lower` (lowering, resolve and Core projection).

**Representation round trip.** `gConstI64_pipeline`: production
`RoundTrip.pipeline (gConstI64 b) = .ok (gConstI64 b)`. That is decompile, render, parse, lower,
resolve and the Core projection.

**Bytes round trip, byte identity, canonical input.** `gConstI64_bytes_roundTrip`: from the
encoder's own bytes `bs`, decode → decompile → render → parse → compile returns `gConstI64 b`,
and re-encoding gives the same `bs`.

**Every accepted encoding.** `bytesClosed_gConstI64` is `RoundTrip.bytesClosed_of_pipeline` on
the fixed point. `gConstI64_bytesClosed_encoded` adds encoder success: the encoder returns some
`bs`, and every decoder-accepted encoding of `gConstI64 b` (not only `bs`) goes through the
production stages back to the module, re-encodes to exactly `.ok bs`, and has
`canonical? = some bs`. Non-canonical inputs are accepted but not reproduced byte for byte; the
claim is equality with the canonical form. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-- Production compile of the parsed located module is the original module. -/
theorem gConstI64_compileCore_located (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) :
    RoundTrip.compileCore (gConstI64AstAt b ls gl) = .ok (gConstI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTrip.compileCore_located b ls gl

/-- **Representation round trip**: the production pipeline is the identity on the family. -/
theorem gConstI64_pipeline (b : BitVec 64) :
    RoundTrip.pipeline (gConstI64 b) = .ok (gConstI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTrip.pipeline b

/-- Production decode of the encoder's bytes is the module. -/
theorem gConstI64_decode_encoded (b : BitVec 64) {bs : List UInt8}
    (he : Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64 b) = .ok bs) :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (gConstI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTrip.decode_encoded b he

/-- **Bytes round trip, byte identity** (canonical encoder input). -/
theorem gConstI64_bytes_roundTrip (b : BitVec 64) :
    ∃ bs ls gl, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64 b) = .ok bs ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (gConstI64 b) ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (gConstI64Ast b) ∧
      Render.render (gConstI64Ast b) = .ok (gConstI64Text b) ∧
      parseString (gConstI64Text b) = .ok (gConstI64AstAt b ls gl) ∧
      RoundTrip.compileCore (gConstI64AstAt b ls gl) = .ok (gConstI64 b) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64 b) = .ok bs :=
  let ⟨bs, he, hd⟩ := gConstI64_encode_decompileBytes b
  let ⟨ls, gl, hp⟩ := parseString_gConstI64Text b
  ⟨bs, ls, gl, he, gConstI64_decode_encoded b he, hd, render_gConstI64Ast b, hp,
    gConstI64_compileCore_located b ls gl, he⟩

/-- Every decoder-accepted encoding of the module closes. No premise. -/
theorem bytesClosed_gConstI64 (b : BitVec 64) : BytesClosed (gConstI64 b) :=
  bytesClosed_of_pipeline (gConstI64_pipeline b)

/-- **Positive byte closure**: the production encoder succeeds with some `bs`, and every
decoder-accepted encoding compiles back and re-encodes to exactly `.ok bs`, its canonical form
`some bs`. No premise. -/
theorem gConstI64_bytesClosed_encoded (b : BitVec 64) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64 b) = .ok bs ∧
      ∀ bytes : ByteArray, Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI64 b) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI64 b) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  let ⟨bs, he⟩ := gConstI64_encode_ok b
  ⟨bs, he, fun _ hb => bytesClosed_encoded (bytesClosed_gConstI64 b) hb he⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
