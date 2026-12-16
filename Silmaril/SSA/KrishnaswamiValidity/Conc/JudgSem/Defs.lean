module

public import Silmaril.SSA.KrishnaswamiCAS.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffGens.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

/-- The safety clause of a judgement.  For an equation: both sides are valid. -/
def Graded.CJudg.Safe : Graded.CJudg T 𝓔 → Prop
  | .reg .part L r P _ => CValidReg9BA L r P
  | .reg .tot L r P _ => CValidRegT9BA L r P
  | .lab .part L t M => CValidLab9BA L t M
  | .lab .tot L t M => CValidLabT9BA L t M
  | .eqReg _ L r r' P => CValidReg9BA L r P ∧ CValidReg9BA L r' P
  | .eqLab _ L t t' M => CValidLab9BA L t M ∧ CValidLab9BA L t' M

/-- The effect clause of a judgement.  It does not depend on the mode.  An equation has none. -/
def Graded.CJudg.Eff (Es : EffSemD16 I) : Graded.CJudg T 𝓔 → Prop
  | .reg _ L r P ε => CEffReg9BA Es L r P (𝓔.fx ε)
  | .lab _ L t M => CEffLab9BA Es L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

/-- The meaning of a judgement, as far as it does not depend on an equality of thread trees. -/
def Graded.CJudg.Valid (Es : EffSemD16 I) (j : Graded.CJudg T 𝓔) : Prop := j.Safe ∧ j.Eff Es

/-! ## The safety clause in a safety relation (notes/concurrent/safety.md 3.1) -/

section SafeIn

variable {Sg : SpecsD16 I}

/-- **(SC)**: what is valid in the relation is valid in SC.  The meaning of an equation is read on
the SC machine, so a rule of equality uses its typing premises through this. -/
def Safety.Moded.ToSCGraded (𝒮 : Safety.Moded T Sg) (𝓔 : Graded.CEffAlg T) : Prop :=
  ∀ j : Graded.CJudg T 𝓔, j.SafeIn 𝒮 → j.Safe

end SafeIn

end Ref

end SSA
