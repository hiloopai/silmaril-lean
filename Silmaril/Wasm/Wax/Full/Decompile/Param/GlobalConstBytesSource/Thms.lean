module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstBytesSource

/-! # From Wasm bytes to the located source of the immutable `i32` global-read module

This is the read-side checkpoint for `gConstI32 b` (#8919), for every `b`. It has no premises.
* `gConstI32_bytes_sourceLocated`: the production encoder writes canonical bytes `bs`. Then:
  1. production `Binary.Core.Decode.decodeModule` reads `bs` back to `gConstI32 b`;
  2. production `Convert.decompileBytes` gives `gConstAst b`;
  3. production `Render.render` gives `gConstText b`;
  4. production `parseString` gives the located template `gConstAstAt b ls gl` (#8941), for
     some `ls` and `gl`.
* `gConstI32_decode_sourceLocated`: the same from **any** bytes the production decoder reads
  to `gConstI32 b`. That includes non-canonical encodings.

**Reader coverage** comes from existing proofs:
* encoder soundness together with decoder completeness (`decode?_encodeModule?`), plus the
  locals limit;
* the decode-premise bridge (#8910);
* `decompile_gConstI32`, `render_gConstAst`, and the located parse (`sourcePrefix_gConstI32_located`).

Encoder success comes from #8916's envelope, through `gConstI32_encode_decompileBytes`. No
encoder or reader profile premise remains.

**Scope.** Bytes, then decode, then decompile, render and parse. There is no compile-back, no
lowering or resolve, and no second AST. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Canonical bytes to the located source**, every literal. -/
theorem gConstI32_bytes_sourceLocated (b : BitVec 32) :
    ∃ bs ls gl, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 b) = .ok bs ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (gConstI32 b) ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (gConstAst b) ∧
      Render.render (gConstAst b) = .ok (gConstText b) ∧
      parseString (gConstText b) = .ok (gConstAstAt b ls gl) := by
  obtain ⟨bs, he, hd⟩ := gConstI32_encode_decompileBytes b
  obtain ⟨ls, gl, hp⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstBytesSource.parse_located b
  exact ⟨bs, ls, gl, he,
    Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstBytesSource.decode_encoded b he, hd,
    render_gConstAst b, hp⟩

/-- **Any bytes the decoder reads to the module**, to the located source. -/
theorem gConstI32_decode_sourceLocated (b : BitVec 32) {bs : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bs = .ok (gConstI32 b)) :
    Convert.decompileBytes bs = .ok (gConstAst b) ∧
      Render.render (gConstAst b) = .ok (gConstText b) ∧
      ∃ ls gl, parseString (gConstText b) = .ok (gConstAstAt b ls gl) :=
  ⟨gConstI32_decompileBytes_of_decode b hd, render_gConstAst b,
    Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstBytesSource.parse_located b⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
