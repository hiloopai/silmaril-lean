module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Parse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms

@[expose] public section

/-! # Proofs: `parseString` of the rendered constant template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem parseString_constText (b : BitVec 32) :
    (parseString (constText b)).map (relocModule Loc.dummy) = .ok (constAst b) := by
  simp only [parseString, parseBytes, LexInt.lex_constText]
  exact parseTokens_constToks b

theorem parseString_constText_sameUpToLoc (b : BitVec 32) :
    ∃ p, parseString (constText b) = .ok p ∧ SameUpToLoc p (constAst b) := by
  have h := parseString_constText b
  cases hp : parseString (constText b) with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    have hr : relocModule Loc.dummy p = constAst b := by
      simpa [Except.map] using h
    refine ⟨p, rfl, (sameUpToLoc_iff Loc.dummy).mpr ?_⟩
    rw [← hr, relocModule_relocModule]

theorem sourcePrefix_constI32 (b : BitVec 32) :
    (RoundTrip.sourcePrefix (constI32 b)).map (relocModule Loc.dummy) = .ok (constAst b) := by
  obtain ⟨p, hp, -⟩ := parseString_constText_sameUpToLoc b
  have h := parseString_constText b
  rw [hp] at h
  have hr : relocModule Loc.dummy p = constAst b := by simpa [Except.map] using h
  rw [RoundTrip.sourcePrefix_of_stages (constI32 b) (constAst b) (constText b) p
    (Silmaril.Wasm.Wax.Full.Decompile.Param.decompile_constI32 b)
    (Silmaril.Wasm.Wax.Full.Decompile.Param.render_constAst b) hp]
  simp [Except.map, hr]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
