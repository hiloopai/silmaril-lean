module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstBytesSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstRoundTrip

/-! # End-to-end round trips of the immutable `i32` global-read module

These compose the actual production stages, for every literal `b` and with no premises:
* the decompiler (`decompile_gConstI32`, #8919);
* the parsed located prefix (`sourcePrefix_gConstI32_located` / `gConstI32_bytes_sourceLocated`,
  #8941 and #8961);
* production lowering (`lowerModule_gConstAstAt`, #9000);
* resolve and Core projection (`resolveToCore_gConstLowered_intSpelling`, #8938);
* the reader and writer facts (#8913, #8916, #8910).

The family identity is exact: everything comes back to `gConstI32 b` itself.

**Representation round trip.** `gConstI32_pipeline`: production
`RoundTrip.pipeline (gConstI32 b) = .ok (gConstI32 b)`. That is decompile, render, parse, lower,
resolve and the Core projection.

**Bytes round trip: byte identity, canonical input only.** `gConstI32_bytes_roundTrip`: from the
encoder's own bytes `bs`, the chain decode → decompile → render → parse → compile returns
`gConstI32 b`, and re-encoding gives the **same** `bs`.

**Any decodable input: byte equivalence, not identity.** `gConstI32_decode_roundTrip`: from any
bytes `bs` the production decoder reads to `gConstI32 b`, the same chain returns `gConstI32 b`. Its
re-encoding is the canonical `bs'`, which decodes to the same module as `bs`. In general
`bs' ≠ bs`: `Tests` gives a non-canonical input, the canonical bytes plus an empty custom section,
whose re-encoding differs from it.

No lowering, elaboration or resolve proof is duplicated here. These are compositions only. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Production compile of the parsed located module is the original module. -/
theorem gConstI32_compileCore_located (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) :
    RoundTrip.compileCore (gConstAstAt b ls gl) = .ok (gConstI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTrip.compileCore_located b ls gl

/-- **Representation round trip**: the production pipeline is the identity on the family. -/
theorem gConstI32_pipeline (b : BitVec 32) :
    RoundTrip.pipeline (gConstI32 b) = .ok (gConstI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTrip.pipeline b

/-- **Bytes round trip, byte identity** (canonical encoder input). -/
theorem gConstI32_bytes_roundTrip (b : BitVec 32) :
    ∃ bs ls gl, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 b) = .ok bs ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (gConstI32 b) ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (gConstAst b) ∧
      Render.render (gConstAst b) = .ok (gConstText b) ∧
      parseString (gConstText b) = .ok (gConstAstAt b ls gl) ∧
      RoundTrip.compileCore (gConstAstAt b ls gl) = .ok (gConstI32 b) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 b) = .ok bs := by
  obtain ⟨bs, ls, gl, he, hd, hdec, hr, hp⟩ := gConstI32_bytes_sourceLocated b
  exact ⟨bs, ls, gl, he, hd, hdec, hr, hp, gConstI32_compileCore_located b ls gl, he⟩

/-- **Any decodable input, byte equivalence**: the chain returns the module, whose canonical
re-encoding `bs'` decodes to the same module as the input. It is not claimed to equal the input. -/
theorem gConstI32_decode_roundTrip (b : BitVec 32) {bs : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bs = .ok (gConstI32 b)) :
    Convert.decompileBytes bs = .ok (gConstAst b) ∧
      Render.render (gConstAst b) = .ok (gConstText b) ∧
      (∃ ls gl, parseString (gConstText b) = .ok (gConstAstAt b ls gl) ∧
        RoundTrip.compileCore (gConstAstAt b ls gl) = .ok (gConstI32 b)) ∧
      ∃ bs', Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 b) = .ok bs' ∧
        Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bs'.toArray⟩ =
          Silmaril.Wasm.Binary.Core.Decode.decodeModule bs := by
  obtain ⟨hdec, hr, ls, gl, hp⟩ := gConstI32_decode_sourceLocated b hd
  obtain ⟨bs', ls', gl', he, hd', -⟩ := gConstI32_bytes_sourceLocated b
  exact ⟨hdec, hr, ⟨ls, gl, hp, gConstI32_compileCore_located b ls gl⟩, bs', he, by rw [hd', hd]⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
