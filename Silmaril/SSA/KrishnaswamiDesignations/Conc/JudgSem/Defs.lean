module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffEx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffGens.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffStep.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffThread.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetySC.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- The safety clause of a judgement.  For an equation: both sides are valid. -/
def CJudg.Safe : CJudg T 𝓔 → Prop
  | .reg .part L r P _ => CValidReg L r P
  | .reg .tot L r P _ => CValidRegT L r P
  | .lab .part L t M => CValidLab L t M
  | .lab .tot L t M => CValidLabT L t M
  | .eqReg _ L r r' P => CValidReg L r P ∧ CValidReg L r' P
  | .eqLab _ L t t' M => CValidLab L t M ∧ CValidLab L t' M

/-- The effect clause of a judgement.  It does not depend on the mode.  An equation has none. -/
def CJudg.Eff (Es : EffSem I) : CJudg T 𝓔 → Prop
  | .reg _ L r P ε => CEffReg Es L r P (𝓔.fx ε)
  | .lab _ L t M => CEffLab Es L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

/-- The meaning of a judgement, as far as it does not depend on an equality of thread trees. -/
def CJudg.Valid (Es : EffSem I) (j : CJudg T 𝓔) : Prop := j.Safe ∧ j.Eff Es

/-! ## The safety clause in a safety relation and in SC (notes/concurrent/safety.md 3.1) -/

section SafeIn

variable {Sg : Specs I.toInterpretation}

/-- **(SC)**: what is valid in the relation is valid in SC.  The meaning of an equation is read on
the SC machine, so a rule of equality uses its typing premises through this. -/
def Safety.Moded.ToSC (𝒮 : Safety.Moded T Sg) (𝓔 : CEffAlg T) : Prop :=
  ∀ j : CJudg T 𝓔, j.SafeIn 𝒮 → j.Safe

end SafeIn

end Ref

end SSA.Designated
