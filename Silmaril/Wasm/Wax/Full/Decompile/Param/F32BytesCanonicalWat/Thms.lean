module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32BytesSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumWat.Thms

/-! # The `f32` constant module: bytes → Wax → Core → canonical Core WAT, exact bits

This composes two merged results and proves nothing new about any stage:
* `F32BytesSource` (#9399): production decode, `decompileBytes`, render, `parseString` and
  `compileCore` return `constF32 b`;
* `NumWat` (#8951): production canonical Core WAT read-back of `constF32 b`, for **every**
  `b : BitVec 32` with exact bits. The stages are `moduleSyntax?`, `renderWatDocument?`,
  `sexpWatFullExec? .core3` and `parseSupported?`. Signed zeros, subnormals, infinities and every
  NaN sign and payload are covered.

* `decoded_canonicalWat_constF32`: from any bytes the production decoder reads as `constF32 b`.
  The equality is of modules; nothing is claimed about those bytes.
* `encoded_canonicalWat_constF32`: from the encoder's own bytes `bs`. Re-encoding gives exactly
  `bs`, so this one has byte identity.

The WAT here is the Binaryen-style canonical printer's text of the *recompiled Core module*. It is
not the text Wax's own `compileWat` emits, which is a separate bridge.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32BytesCanonicalWat

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

/-- **Decoder entry**: decoded bytes, through Wax, back to `constF32 b`, whose canonical Core WAT
reads back exactly. -/
theorem decoded_canonicalWat_constF32 (b : BitVec 32) {bytes : ByteArray}
    (hd : Binary.Core.Decode.decodeModule bytes = .ok (constF32 b)) :
    ∃ s ls lc, Convert.decompileBytes bytes = .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) ∧
      Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) ∧
      RoundTrip.compileCore (constF32AstAt b ls lc) = .ok (constF32 b) ∧
      canonicalReadback? (constF32 b) = some (constF32 b) :=
  let ⟨s, ls, lc, h1, h2, h3, h4⟩ := F32BytesSource.constF32_decoded_source_compile b hd
  ⟨s, ls, lc, h1, h2, h3, h4, constF32_canonicalReadback b⟩

/-- **Encoder entry**: the canonical singleton bytes, with byte identity on re-encoding, and exact
canonical Core WAT read-back of the recompiled module. -/
theorem encoded_canonicalWat_constF32 (b : BitVec 32) :
    ∃ bs s ls lc, encodeModule? (constF32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) ∧
      Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) ∧
      RoundTrip.compileCore (constF32AstAt b ls lc) = .ok (constF32 b) ∧
      (RoundTrip.compileCore (constF32AstAt b ls lc) >>= encodeModule?) = .ok bs ∧
      canonicalReadback? (constF32 b) = some (constF32 b) :=
  let ⟨bs, s, ls, lc, h1, h2, h3, h4, h5, h6⟩ := F32BytesSource.constF32_bytes_source_compile b
  ⟨bs, s, ls, lc, h1, h2, h3, h4, h5, h6, constF32_canonicalReadback b⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32BytesCanonicalWat
