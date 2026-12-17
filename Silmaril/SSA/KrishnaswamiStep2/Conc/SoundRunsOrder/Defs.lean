module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRunsOrder.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- A judgement is valid on runs, with its effect clause on the order on runs.  A typing of the
partial mode is valid on runs; one of the total mode is safe in the total mode; both sides of an
equation are valid on runs. -/
def CJudg.Valid (j : CJudg T 𝓔) : Prop := j.Safe ∧ j.Eff

/-- **The meaning of a judgement, on runs and on the order.**  A typing is valid on runs and has
the effect clause on the order.  An equation with the flag `b` holds of `E b`, an equality on
runs. -/
def CJudg.Sem (E : Bool → EqSemRuns T) : CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.Valid
  | j@(.lab _ _ _ _) => j.Valid

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- The meaning of a judgement in a moded safety relation, with the equality on runs and the effect
clause on the order.  A typing is valid in the relation of its mode, and has the effect clause on
the order.  An equation holds of the equality of thread trees on runs. -/
def CJudg.SemIn (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T) :
    CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.SafeIn 𝒮 ∧ j.Eff
  | j@(.lab _ _ _ _) => j.SafeIn 𝒮 ∧ j.Eff

/-- (D11), on runs and on the order: each law holds of the relation at each part of its type.  The
typings that an instance of a law has as premises are valid on runs and have their effect clause on
the order (`CJudg.Valid`); its two sides are valid on runs. -/
def _root_.SSA.Vff77e904.SC.EqSemRuns.SatOrder (E : EqSemRuns T) (𝓔 : CEffAlg T) (Ax : CAx T)
    (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ},
    CLaw 𝓔 Ax (fun j => j.Valid) b L r r' P → (scRuns T).ValidReg L r P →
    (scRuns T).ValidReg L r' P → CEqRegRuns E L r r' P

end Ref

end SSA.Vff77e904
