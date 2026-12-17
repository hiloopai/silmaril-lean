module

public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.TotalMode.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSoundIn.SC.Conc.TotalMode

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`8360033b656a3b51a45fcdc93550dac5f49a034f`.
In Krishnaswami’s terminology the total relation “of today” is `scTot`.
See the [total-mode guide](../../../../../../docs/ssa/ssa-v2/krishnaswami-sound-in.md).
-/

@[expose] public section

namespace SSA.V8360033b

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref (CJudg CEffAlg CLaw)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- At the relation of the total mode of today, `CJudg.SafeT` is `CJudg.Safe`. -/
theorem CJudg.safeT_scTot (j : CJudg T 𝓔) : CJudg.SafeT (scTot T) j ↔ j.Safe :=
  Proofs.CJudg.safeT_scTot j

/-- At the relation of the total mode of today, `CJudg.ValidT` is `CJudg.Valid`. -/
theorem CJudg.validT_scTot (j : CJudg T 𝓔) : CJudg.ValidT (scTot T) j ↔ j.Valid :=
  and_congr_left' (CJudg.safeT_scTot j)

/-- `ToRuns` gives `ToRunsPart`. -/
theorem Safety.Moded.ToRuns.toRunsPart {𝒮 : Specified.Ref.Safety.Moded T Sg.lift}
    (h : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔) :
    Safety.Moded.ToRunsPart 𝒮 𝓔 :=
  Proofs.Safety.Moded.ToRuns.toRunsPart h

/-- Under `ToRuns` the relation of the total mode of `𝒮` is inside that of today. -/
theorem Safety.Moded.ToRuns.safeT_tot {𝒮 : Specified.Ref.Safety.Moded T Sg.lift}
    (h : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔)
    (j : CJudg T 𝓔) (hj : CJudg.SafeT (𝒮.rel .tot).toSafeRel j) : CJudg.SafeT (scTot T) j :=
  Proofs.Safety.Moded.ToRuns.safeT_tot h j hj

/-- A judgement that has its meaning in a relation whose judgements at the partial mode are valid
on runs is valid on runs, with a typing of the total mode read in the relation of the total mode,
and has its effect clause on the order. -/
theorem CJudg.SemIn.validT {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : CJudg T 𝓔} (h : j.SemIn 𝒮 E) (hS : Safety.Moded.ToRunsPart 𝒮 𝓔) :
    CJudg.ValidT (𝒮.rel .tot).toSafeRel j :=
  Proofs.CJudg.SemIn.validT h hS

/-- `SatOrderIn` at a relation of the total mode gives it at a smaller one. -/
theorem _root_.SSA.V8360033b.SC.EqSemRuns.SatOrderIn.anti {E : EqSemRuns T} {𝓔 : CEffAlg T} {Ax : CAx T}
    {Rt Rt' : Designated.Ref.SafeRel T} {b : Bool} (hRt : ∀ j : CJudg T 𝓔, CJudg.SafeT Rt' j → CJudg.SafeT Rt j)
    (h : SC.EqSemRuns.SatOrderIn E 𝓔 Ax Rt b) : SC.EqSemRuns.SatOrderIn E 𝓔 Ax Rt' b :=
  fun hl => h (hl.mono fun j hj => ⟨hRt j hj.1, hj.2⟩)

/-- At the relation of the total mode of today, `SatOrderIn` is `SatOrder`. -/
theorem _root_.SSA.V8360033b.SC.EqSemRuns.satOrderIn_scTot {E : EqSemRuns T} {𝓔 : CEffAlg T} {Ax : CAx T}
    {b : Bool} : SC.EqSemRuns.SatOrderIn E 𝓔 Ax (scTot T) b ↔ Vff77e904.SC.EqSemRuns.SatOrder E 𝓔 Ax b :=
  ⟨fun h {_ _ _ _ _ _ _} hl => h (hl.mono fun j hj => (CJudg.validT_scTot j).2 hj),
    fun h {_ _ _ _ _ _ _} hl => h (hl.mono fun j hj => (CJudg.validT_scTot j).1 hj)⟩

/-- `DetSoundOrderIn` at a relation of the total mode gives it at a smaller one. -/
theorem _root_.SSA.V8360033b.SC.EqSemRuns.DetSoundOrderIn.anti {E : EqSemRuns T} {Rt Rt' : Designated.Ref.SafeRel T}
    (hRt : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Rt'.ValidReg L r P → Rt.ValidReg L r P)
    (h : SC.EqSemRuns.DetSoundOrderIn E Rt) : SC.EqSemRuns.DetSoundOrderIn E Rt' :=
  fun hv he hnb ht he' hdet hnb' heq => h hv he hnb (hRt ht) he' hdet hnb' heq

/-- At the relation of the total mode of today, `DetSoundOrderIn` is `DetSoundOrder`. -/
theorem _root_.SSA.V8360033b.SC.EqSemRuns.detSoundOrderIn_scTot {E : EqSemRuns T} :
    SC.EqSemRuns.DetSoundOrderIn E (scTot T) ↔ V4b3f8f5b.SC.EqSemRuns.DetSoundOrder E :=
  Iff.rfl

/-- Under `ToRuns`, `SatOrder` gives `SatOrderIn` at the relation of the total mode of `𝒮`. -/
theorem Safety.Moded.ToRuns.satOrderIn {𝒮 : Specified.Ref.Safety.Moded T Sg.lift}
    (h𝒮 : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔)
    {E : EqSemRuns T} {Ax : CAx T} {b : Bool} (h : Vff77e904.SC.EqSemRuns.SatOrder E 𝓔 Ax b) :
    SC.EqSemRuns.SatOrderIn E 𝓔 Ax (𝒮.rel .tot).toSafeRel b :=
  SC.EqSemRuns.SatOrderIn.anti (Safety.Moded.ToRuns.safeT_tot h𝒮) (SC.EqSemRuns.satOrderIn_scTot.2 h)

/-- Under `ToRuns`, `DetSoundOrder` gives `DetSoundOrderIn` at the relation of the total mode of
`𝒮`. -/
theorem Safety.Moded.ToRuns.detSoundOrderIn {𝒮 : Specified.Ref.Safety.Moded T Sg.lift}
    (h𝒮 : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔)
    {E : EqSemRuns T} (h : V4b3f8f5b.SC.EqSemRuns.DetSoundOrder E) :
    SC.EqSemRuns.DetSoundOrderIn E (𝒮.rel .tot).toSafeRel :=
  SC.EqSemRuns.DetSoundOrderIn.anti
    (fun {_ _ _ L r P} ht => Safety.Moded.ToRuns.safeT_tot h𝒮 (.reg .tot L r P 𝓔.one) ht)
    (SC.EqSemRuns.detSoundOrderIn_scTot.2 h)

end Ref
end SSA.V8360033b
