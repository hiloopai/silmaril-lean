module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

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

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
