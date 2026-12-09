module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCompile

@[expose] public section

/-! # Proofs: the pipeline on the constant template, from the lowering hypotheses -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem toUInt32_toNat_toBitVec (b : BitVec 32) : b.toNat.toUInt32.toBitVec = b := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt32]

theorem pipeline_constI32_of (b : BitVec 32) (L : String → Target.Text.Module)
    (hlow : Lower.lowerModule (constAst b) = .ok (L (Literal.intSpelling b)))
    (hres : ∀ s v, Resolve.intBits 32 s = .ok v →
      resolveToCore (L s) = .ok (constI32 v.toUInt32.toBitVec))
    (htrans : ∀ p w, parseString (constText b) = .ok p →
      Lower.lowerModule (constAst b) = .ok w → Lower.lowerModule p = .ok w) :
    RoundTrip.pipeline (constI32 b) = .ok (constI32 b) := by
  obtain ⟨p, hp, -⟩ := parseString_constText_sameUpToLoc b
  have hsrc : RoundTrip.sourcePrefix (constI32 b) = .ok p :=
    RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_constI32 b) (render_constAst b) hp
  have hlowp := htrans p _ hp hlow
  have hr := hres _ _ (Literal.intBits_intSpelling (by decide) b)
  rw [toUInt32_toNat_toBitVec] at hr
  have hc : RoundTrip.compileCore p = Lower.lowerModule p >>= resolveToCore := rfl
  simp only [RoundTrip.pipeline, hsrc, hc, hlowp, bind, Except.bind, hr]

theorem pipeline_constI32 (b : BitVec 32)
    (hlow : Lower.lowerModule (constAst b) = .ok (constLowered (Literal.intSpelling b)))
    (htrans : ∀ p w, parseString (constText b) = .ok p →
      Lower.lowerModule (constAst b) = .ok w → Lower.lowerModule p = .ok w) :
    RoundTrip.pipeline (constI32 b) = .ok (constI32 b) :=
  pipeline_constI32_of b constLowered hlow resolveToCore_constLowered htrans

theorem pipeline_constI32_of_sameUpToLoc (b : BitVec 32)
    (h : ∀ p, SameUpToLoc p (constAst b) →
      Lower.lowerModule p = .ok (constLowered (Literal.intSpelling b))) :
    RoundTrip.pipeline (constI32 b) = .ok (constI32 b) := by
  refine pipeline_constI32 b (h _ (SameUpToLoc.equivalence.refl _)) ?_
  intro p w hp hw
  obtain ⟨p', hp', hsame⟩ := parseString_constText_sameUpToLoc b
  rw [hp] at hp'
  cases hp'
  rw [h (constAst b) (SameUpToLoc.equivalence.refl _)] at hw
  rw [h p hsame, hw]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
