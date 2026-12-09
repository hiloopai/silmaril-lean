module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyPrefix.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms

@[expose] public section

/-! # Proofs: composing the list template's stages with the lexer obligation -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyPrefix

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem parseString_of {fs : List (String × BitVec 32)} (hlex : Task.lexManyConstText fs) :
    ∃ p, parseString (manyConstText fs) = .ok p ∧ relocModule Loc.dummy p = manyConstAst fs := by
  obtain ⟨ts, hl, hk⟩ := hlex
  obtain ⟨p, hp, hr⟩ := parseTokens_manyKinds hk
  exact ⟨p, by simp only [parseString, parseBytes, hl, hp], hr⟩

theorem parseString_sameUpToLoc_of {fs : List (String × BitVec 32)}
    (hlex : Task.lexManyConstText fs) :
    ∃ p, parseString (manyConstText fs) = .ok p ∧ SameUpToLoc p (manyConstAst fs) := by
  obtain ⟨p, hp, hr⟩ := parseString_of hlex
  exact ⟨p, hp, (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hr, relocModule_relocModule])⟩

theorem sourcePrefix_of (fs : List (String × BitVec 32)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hlex : Task.lexManyConstText fs) :
    (RoundTrip.sourcePrefix (manyConstI32 fs)).map (relocModule Loc.dummy) =
      .ok (manyConstAst fs) := by
  obtain ⟨p, hp, hr⟩ := parseString_of hlex
  rw [RoundTrip.sourcePrefix_of_stages (manyConstI32 fs) (manyConstAst fs) (manyConstText fs) p
    (decompile_manyConstI32 fs hlen hnd) (render_manyConstI32 fs) hp]
  simp [Except.map, hr]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyPrefix
