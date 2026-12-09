module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytesBound.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms

@[expose] public section

/-! # Encoder bytes to a parsed AST, for the two byte-covered subprofiles

For the parameter-write profile (`pwMod`) and the declared-locals profile (`dMod`), within the
stated bounds, the chain is:

1. the production encoder `encodeModule?` writes bytes `bs`;
2. production `Convert.decompileBytes` reads `bs` to the canonical AST `A`;
3. production `Render.render` renders `A` as text;
4. production `parseString` parses that text back to `p`, and `p` equals `A` up to locations
   (`SameUpToLoc`).

Each theorem reuses the bounded byte theorem (`pwMod_encode_decompileBytes`,
`dMod_encode_decompileBytes`) and the render/parse conjuncts of the existing source-prefix
theorem (`sourcePrefix_pw`, `sourcePrefix_d`). Both start from the same AST.

**Scope.** These are encoder-produced bytes, taken to a parsed AST up to locations. They are
not a recompilation: there is no WAX elaboration, lowering or compilation back to Wasm, and no
semantic equivalence. Arbitrary input bytes are not covered, and nothing is stated for the
case where a bound fails. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Parameter-write profile: encoder bytes to a parsed AST up to locations.** -/
theorem pwMod_bytes_renderParse (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree))
    (e : OpTree) (hbound : pwBound ws e + 8 < 2 ^ 32) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t ws e)]) ∧
      Render.render (xtreesAstL [("run", pwFn t ws e)]) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (xtreesAstL [("run", pwFn t ws e)]) := by
  obtain ⟨bs, henc, hdec⟩ := pwMod_encode_decompileBytes t ws e hbound
  obtain ⟨str, p, -, hr, hp, hs⟩ := sourcePrefix_pw t ws e
  exact ⟨bs, str, p, henc, hdec, hr, hp, hs⟩

/-- **Declared-locals profile: encoder bytes to a parsed AST up to locations.** -/
theorem dMod_bytes_renderParse (f : DFn) (hnl : f.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (dMod f) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (xtreesAstL [("run", f.toX)]) := by
  obtain ⟨bs, henc, hdec⟩ := dMod_encode_decompileBytes f hnl hbound
  obtain ⟨str, p, -, hr, hp, hs⟩ := sourcePrefix_d f
  exact ⟨bs, str, p, henc, hdec, hr, hp, hs⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
