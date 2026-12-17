module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundRunsOrder.Thms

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

/-- The safety clause on runs, with a typing of the total mode read in the relation `Rt`: a typing
of the partial mode is valid on runs, one of the total mode is valid in `Rt`; both sides of an
equation are valid on runs.  At the relation of the total mode of today it is `CJudg.Safe`
(`CJudg.safeT_scTot`). -/
def CJudg.SafeT (Rt : Designated.Ref.SafeRel T) : CJudg T 𝓔 → Prop
  | .reg .part L r P _ => (scRuns T).ValidReg L r P
  | .reg .tot L r P _ => Rt.ValidReg L r P
  | .lab .part L t M => (scRuns T).ValidLab L t M
  | .lab .tot L t M => Rt.ValidLab L t M
  | .eqReg _ L r r' P => (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P
  | .eqLab _ L t t' M => (scRuns T).ValidLab L t M ∧ (scRuns T).ValidLab L t' M

/-- A judgement is valid on runs with a typing of the total mode read in `Rt`, and has its effect
clause on the order on runs. -/
def CJudg.ValidT (Rt : Designated.Ref.SafeRel T) (j : CJudg T 𝓔) : Prop := CJudg.SafeT Rt j ∧ j.Eff

/-- **What is valid at the partial mode is valid on runs**: what is valid in the moded relation
`𝒮` is valid on runs with a typing of the total mode read in the relation of the total mode of
`𝒮`.  At the total mode it says nothing; at the partial mode and for an equation it says that
validity in `𝒮` is validity on runs.  It takes the place of `Safety.Moded.ToRuns`, which reads a
typing of the total mode in the relation of today (`ToRuns.toRunsPart`). -/
def Safety.Moded.ToRunsPart (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (𝓔 : CEffAlg T) : Prop :=
  ∀ j : CJudg T 𝓔, j.SafeIn 𝒮 → CJudg.SafeT (𝒮.rel .tot).toSafeRel j

/-- (D11), on runs and on the order, with a typing of the total mode read in the relation `Rt`:
`SatOrder` with the typing premises of a law read by `CJudg.ValidT Rt`.  At the relation of today
it is `SatOrder` (`satOrderIn_scTot`). -/
def _root_.SSA.V8360033b.SC.EqSemRuns.SatOrderIn (E : EqSemRuns T) (𝓔 : CEffAlg T) (Ax : CAx T)
    (Rt : Designated.Ref.SafeRel T) (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ},
    CLaw 𝓔 Ax (fun j => CJudg.ValidT Rt j) b L r r' P → (scRuns T).ValidReg L r P →
    (scRuns T).ValidReg L r' P → CEqRegRuns E L r r' P

/-- What the rule `det` asks of an equality on runs, with the effects of its two typing premises
read on the order, and its premise of the total mode valid in the relation `Rt`.  At the relation
of today it is `DetSoundOrder` (`detSoundOrderIn_scTot`). -/
def _root_.SSA.V8360033b.SC.EqSemRuns.DetSoundOrderIn (E : EqSemRuns T) (Rt : Designated.Ref.SafeRel T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r r' : CTm T Γ ξ l .reg}
    {δ δ' : Fx},
    (scRuns T).ValidReg L r P → V4b3f8f5b.SC.CEffRegR L r P δ → δ.has .nb →
    Rt.ValidReg L r' P → V4b3f8f5b.SC.CEffRegR L r' P δ' → δ'.has .det → δ'.has .nb →
    CEqRegRuns E L (CTm.choice r r') r' P → CEqRegRuns E L r r' P

end Ref
end SSA.V8360033b
