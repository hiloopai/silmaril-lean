module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumFinite.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL Silmaril.Wasm.Wax.Full.LexInt

theorem isEmpty_of_reloc {h : Hints} (hh : relocHints Loc.dummy h = {}) :
    Lower.Hints.isEmpty h = true := by
  obtain ⟨b, f, t⟩ := h
  cases b <;> cases f <;> cases t <;> simp_all [relocHints, Lower.Hints.isEmpty]

theorem reloc_float_inv {e : Instr Loc} {s : String}
    (h : relocInstr Loc.dummy e = .mk (.float s) Loc.dummy {}) :
    ∃ lo hl, e = .mk (.float s) lo hl := by
  obtain ⟨d, l, hh⟩ := e
  simp only [relocInstr, Instr.mk.injEq] at h
  obtain ⟨hd, -, -⟩ := h
  cases d <;> simp [relocDesc] at hd
  subst hd; exact ⟨_, _, rfl⟩

theorem reloc_f32CastAt_inv {e : Instr Loc} {s : String}
    (h : relocInstr Loc.dummy e = f32CastAt s Loc.dummy {} Loc.dummy {}) :
    ∃ lo hl lc hc, e = f32CastAt s lo hl lc hc ∧
      Lower.Hints.isEmpty hl = true ∧ Lower.Hints.isEmpty hc = true := by
  obtain ⟨d, l, hh⟩ := e
  simp only [relocInstr, f32CastAt, Instr.mk.injEq] at h
  obtain ⟨hd, -, hhh⟩ := h
  cases d <;> simp [relocDesc] at hd
  rename_i v t
  obtain ⟨hv, ht⟩ := hd
  obtain ⟨vd, vl, vh⟩ := v
  simp only [relocInstr, Instr.mk.injEq] at hv
  obtain ⟨hvd, -, hvh⟩ := hv
  cases vd <;> simp [relocDesc] at hvd
  subst hvd
  cases t <;> simp [relocCastType] at ht
  rename_i t; cases t <;> simp [relocValType] at ht
  exact ⟨_, _, _, _, rfl, isEmpty_of_reloc hvh, isEmpty_of_reloc hhh⟩

theorem reloc_f32NegCastAt_inv {e : Instr Loc} {s : String}
    (h : relocInstr Loc.dummy e =
      f32NegCastAt s Loc.dummy {} Loc.dummy Loc.dummy {} Loc.dummy {}) :
    ∃ li hi lop lo hl lc hc, e = f32NegCastAt s li hi lop lo hl lc hc ∧
      Lower.Hints.isEmpty hl = true ∧ Lower.Hints.isEmpty hc = true := by
  obtain ⟨d, l, hh⟩ := e
  simp only [relocInstr, f32NegCastAt, negFloatAt, Instr.mk.injEq] at h
  obtain ⟨hd, -, hhh⟩ := h
  cases d <;> simp [relocDesc] at hd
  rename_i v t
  obtain ⟨hv, ht⟩ := hd
  obtain ⟨vd, vl, vh⟩ := v
  simp only [relocInstr, Instr.mk.injEq] at hv
  obtain ⟨hvd, -, hvh⟩ := hv
  cases vd <;> simp [relocDesc] at hvd
  rename_i o a
  obtain ⟨ho, ha⟩ := hvd
  obtain ⟨od, ol⟩ := o
  simp only [relocLocated, Located.mk.injEq] at ho
  obtain ⟨rfl, -⟩ := ho
  obtain ⟨lo', hl', rfl⟩ := reloc_float_inv ha
  cases t <;> simp [relocCastType] at ht
  rename_i t; cases t <;> simp [relocValType] at ht
  exact ⟨_, _, _, _, _, _, _, rfl, isEmpty_of_reloc hvh, isEmpty_of_reloc hhh⟩

/-- The parsed `f32` literal, at its source locations, elaborates and lowers to one constant whose
text the resolver reads back as `b`. -/
theorem expr_elab_lower_f32 (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] })
    {ts : Array LToken} {n i : Nat} {r : List Token}
    (h : (KL ts).drop i =
      f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ .semi :: r) :
    ∃ e, frun (Parse.expr ts (n + 8) 0 false) i = .ok ((e, .plain), i +
        (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)).length) ∧
      relocInstr Loc.dummy e = Decompile.Convert.floatLit .f32 b ∧
      ∃ j st', ((elabWith (configWith refs false) e).run env).run st = .ok (j, st') ∧
        st'.store = f32CastStore ∧
        ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
          .ok ([.const (.f32 (signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)))],
            lst) ∧
        Resolve.floatBits .f32
          (signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) = .ok b.toNat := by
  obtain ⟨e, hp, hr⟩ := exprF32Lit b ts n i r h
  refine ⟨e, hp, hr, ?_⟩
  have hbits : Resolve.floatBits .f32
      (signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) = .ok b.toNat :=
    floatBits_decompiled .f32 b
  cases hn : floatNeg 8 23 b.toNat
  · rw [F32FloatLitCompose.floatLit_f32_pos b hn] at hr
    obtain ⟨lo, hl, lc, hc, rfl, hhl, hhc⟩ := reloc_f32CastAt_inv hr
    refine ⟨_, _, F32CastDispatch.elabWith_f32Cast refs env st _ _ _ _ _
      (F32ClassifierFinite.floatType_f32 b) hs, rfl, ?_, ?_⟩
    · simpa [signedText] using F32CastLower.lowerWith_f32Cast lanes _ lst _ _ _ _ _ hhl hhc
        (F32CastLower.valType_f32CastStore info _ _ _)
    · rw [hn] at hbits; exact hbits
  · rw [F32FloatLitCompose.floatLit_f32_neg b hn] at hr
    obtain ⟨li, hi, lop, lo, hl, lc, hc, rfl, hhl, hhc⟩ := reloc_f32NegCastAt_inv hr
    refine ⟨_, _, F32NegCastDispatch.elabWith_f32NegCast_bits refs env st b _ _ _ _ _ _ _ hs,
      rfl, ?_, ?_⟩
    · simpa [signedText] using F32NegCastLower.lowerWith_f32NegCast lanes _ lst _ _ _ _ _ _ _ _
        hhl hhc (F32CastLower.valType_f32CastStore info _ _ _)
    · rw [hn] at hbits; exact hbits

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLower
