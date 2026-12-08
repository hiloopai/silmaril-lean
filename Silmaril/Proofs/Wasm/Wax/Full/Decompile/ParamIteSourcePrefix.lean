module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the shared `if` model's source prefix -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem parse_iModText (c a b : BTree) :
    ∃ p, parseBytes (iModText c a b).toUTF8 = .ok p ∧ parseString (iModText c a b) = .ok p ∧
      SameUpToLoc p (iAst c a b) := by
  obtain ⟨ts, hl, hk⟩ := lex_iModule c a b
  obtain ⟨p, hp, hrel⟩ := IteTopParse.parseTokens_i c a b hk
  have hb : parseBytes (iModText c a b).toUTF8 = .ok p := by simp only [parseBytes, hl, hp]
  refine ⟨p, hb, hb, ?_⟩
  rw [ast_i]
  unfold SameUpToLoc
  rw [← relocModule_relocModule ⟨0, 0⟩ Loc.dummy p, hrel]

theorem sourcePrefix_ite (c a b : BTree) :
    ∃ str p, Convert.decompile (iMod c a b) = .ok (iAst c a b) ∧
      Render.render (iAst c a b) = .ok str ∧ parseBytes str.toUTF8 = .ok p ∧
      parseString str = .ok p ∧ SameUpToLoc p (iAst c a b) := by
  obtain ⟨p, hb, hs, hsame⟩ := parse_iModText c a b
  exact ⟨iModText c a b, p, decompile_i c a b, render_iModule c a b, hb, hs, hsame⟩

theorem roundTrip_sourcePrefix_ite (c a b : BTree) :
    ∃ p, RoundTrip.sourcePrefix (iMod c a b) = .ok p ∧ SameUpToLoc p (iAst c a b) := by
  obtain ⟨str, p, hd, hr, -, hp, hsame⟩ := sourcePrefix_ite c a b
  refine ⟨p, ?_, hsame⟩
  simp only [RoundTrip.sourcePrefix, hd, hr, hp, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix
