module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumFinite.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch

theorem floatLit_f32_pos (b : BitVec 32) (h : floatNeg 8 23 b.toNat = false) :
    Decompile.Convert.floatLit .f32 b =
      f32CastAt (floatMag 8 23 b.toNat) Loc.dummy {} Loc.dummy {} := by
  simp only [floatNeg] at h
  have h' : ¬ b.toNat / 2147483648 % 2 = 1 := by simpa using h
  simp [Decompile.Convert.floatLit, f32CastAt, floatMag, Decompile.Convert.mk, Instr.noLoc,
    Instr.ofDesc]
  split
  · rename_i hh
    have : b.toNat / 2147483648 % 2 = 1 := hh
    omega
  · rfl

theorem floatLit_f32_neg (b : BitVec 32) (h : floatNeg 8 23 b.toNat = true) :
    Decompile.Convert.floatLit .f32 b =
      f32NegCastAt (floatMag 8 23 b.toNat) Loc.dummy {} Loc.dummy Loc.dummy {} Loc.dummy {} := by
  simp only [floatNeg] at h
  have h' : b.toNat / 2147483648 % 2 = 1 := by simpa using h
  simp [Decompile.Convert.floatLit, f32NegCastAt, negFloatAt, floatMag, Decompile.Convert.mk,
    Decompile.Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc]
  split
  · rfl
  · rename_i hh
    have : ¬ b.toNat / 2147483648 % 2 = 1 := hh
    omega

theorem isEmpty_nil : Lower.Hints.isEmpty {} = true := rfl

theorem elabWith_lowerWith_floatLit_f32 (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ∃ j st', ((elabWith (configWith refs false) (Decompile.Convert.floatLit .f32 b)).run env).run
          st = .ok (j, st') ∧ st'.store = f32CastStore ∧
      ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
        .ok ([.const (.f32 (signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)))], lst) := by
  cases hn : floatNeg 8 23 b.toNat
  · rw [floatLit_f32_pos b hn]
    refine ⟨_, _, F32CastDispatch.elabWith_f32Cast refs env st _ _ _ _ _
      (F32ClassifierFinite.floatType_f32 b) hs, rfl, ?_⟩
    simpa [signedText] using F32CastLower.lowerWith_f32Cast lanes _ lst _ _ _ _ _ isEmpty_nil
      isEmpty_nil (F32CastLower.valType_f32CastStore info _ _ _)
  · rw [floatLit_f32_neg b hn]
    refine ⟨_, _, F32NegCastDispatch.elabWith_f32NegCast_bits refs env st b _ _ _ _ _ _ _ hs,
      rfl, ?_⟩
    simpa [signedText] using F32NegCastLower.lowerWith_f32NegCast lanes _ lst _ _ _ _ _ _ _ _
      isEmpty_nil isEmpty_nil (F32CastLower.valType_f32CastStore info _ _ _)

theorem elabWith_lowerWith_floatLit_f32_bits (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ∃ j st' lit, ((elabWith (configWith refs false) (Decompile.Convert.floatLit .f32 b)).run
          env).run st = .ok (j, st') ∧
      ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
        .ok ([.const (.f32 lit)], lst) ∧
      Resolve.floatBits .f32 lit = .ok b.toNat := by
  obtain ⟨j, st', hel, -, hlo⟩ := elabWith_lowerWith_floatLit_f32 refs lanes env st info lst b hs
  exact ⟨j, st', _, hel, hlo, floatBits_decompiled .f32 b⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose
