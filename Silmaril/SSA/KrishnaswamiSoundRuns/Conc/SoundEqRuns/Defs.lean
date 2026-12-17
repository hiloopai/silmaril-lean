module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.SoundRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqCongRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqEffRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqSafeRuns.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqLawSatRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundEqRuns.lean
   Revision bef04c9a2dff898a97acce06c42bdf1cdf917c57.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- Interpret equations by the selected run equality and typings by run safety and `Es`. -/
def _root_.SSA.Designated.Ref.CJudg.SemRuns (E : Bool → EqSemRuns T) (Es : EffSem I) : CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.ValidRuns Es
  | j@(.lab _ _ _ _) => j.ValidRuns Es

/-- Use `E₀` for inner equations and `E₁` for outer equations. -/
def _root_.SSA.SC.EqSemRuns.pick (E₀ E₁ : EqSemRuns T) : Bool → EqSemRuns T
  | false => E₀
  | true => E₁

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Every judgment safe in the chosen moded relation satisfies the SC safety clause on runs. -/
def _root_.SSA.Specified.Ref.Safety.Moded.ToRuns
    (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (𝓔 : CEffAlg T) : Prop :=
  ∀ j : CJudg T 𝓔, Specified.Ref.CJudg.SafeIn 𝒮 j → j.SafeRuns

/-- The SC relation with partial validity on runs satisfies `ToRuns`. -/
theorem _root_.SSA.Specified.Ref.scRunsSafety_toRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).ToRuns 𝓔 :=
  fun j => (CJudg.safeIn_scRuns hE hI hW1 hL hSg j).1

/-- Inclusion in SC safety implies inclusion in run safety. -/
theorem _root_.SSA.Specified.Ref.Safety.Moded.ToSC.toRuns
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} (h : 𝒮.ToSC 𝓔) : 𝒮.ToRuns 𝓔 :=
  fun j hj => (h j hj).safeRuns

/-- Structural SC safety implies the safety clause on runs. -/
theorem _root_.SSA.Specified.Ref.scSafety_toRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : (Specified.Ref.scSafety hE hI hW1 hL hSg).ToRuns 𝓔 :=
  (Specified.Ref.scSafety_toSC hE hI hW1 hL hSg).toRuns

/-- Interpret typings using `𝒮` and `Es`, and equations on runs. -/
def _root_.SSA.Designated.Ref.CJudg.SemInRuns
    (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T) (Es : EffSem I) :
    CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => Specified.Ref.CJudg.SafeIn 𝒮 j ∧ j.Eff Es
  | j@(.lab _ _ _ _) => Specified.Ref.CJudg.SafeIn 𝒮 j ∧ j.Eff Es

end Ref

end SSA.RunOrder

namespace SSA.Ref.CJudg
export _root_.SSA.Designated.Ref.CJudg (SemRuns SemInRuns)
end SSA.Ref.CJudg

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (pick)
end SSA.Designated.SC.EqSemRuns

namespace SSA.Ref.Safety.Moded
export _root_.SSA.Specified.Ref.Safety.Moded (ToRuns)
end SSA.Ref.Safety.Moded

namespace SSA.Ref
export _root_.SSA.Specified.Ref (scRunsSafety_toRuns scSafety_toRuns)
end SSA.Ref

namespace SSA.Specified.Ref.Safety.Moded.ToSC
end SSA.Specified.Ref.Safety.Moded.ToSC

namespace SSA.Ref.Safety.Moded.ToSC
export _root_.SSA.Specified.Ref.Safety.Moded.ToSC (toRuns)
end SSA.Ref.Safety.Moded.ToSC
