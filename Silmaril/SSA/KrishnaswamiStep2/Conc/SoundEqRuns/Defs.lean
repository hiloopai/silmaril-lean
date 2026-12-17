module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqCongRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqEffRuns.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.Conc.EffSafe.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffGens.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqSafeRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SafetySound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundEqRuns.lean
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

/-- The meaning of a judgement, on runs.  A typing is valid on runs, with its effect clause.
`E b` is the equality of thread trees on runs for the equations with the flag `b`. -/
def CJudg.SemRunsSeg (E : Bool → EqSemRuns T) (Es : EffSem I) : CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.ValidRunsSeg Es
  | j@(.lab _ _ _ _) => j.ValidRunsSeg Es

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- **(Runs)**: what is valid in the relation is valid on runs.  The meaning of an equation is read
on runs, so a rule of equality uses its typing premises through this. -/
def Safety.Moded.ToRuns (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (𝓔 : CEffAlg T) : Prop :=
  ∀ j : CJudg T 𝓔, j.SafeIn 𝒮 → j.Safe

/-- The meaning of a judgement in a moded safety relation, with the equality on runs.  A typing is
valid in the relation of its mode, and has the predicates of its effect.  An equation holds of the
equality of thread trees on runs; there is no guard. -/
def CJudg.SemInRunsSeg (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T) (Es : EffSem I) :
    CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.SafeIn 𝒮 ∧ j.EffSeg Es
  | j@(.lab _ _ _ _) => j.SafeIn 𝒮 ∧ j.EffSeg Es

end Ref

end SSA.Vff77e904
