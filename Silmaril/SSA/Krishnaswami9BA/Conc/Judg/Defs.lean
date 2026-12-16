module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Judg.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Step.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetySC.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.StepTot.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.ThreadTot.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffAlg.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStep.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffThread.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffRo.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffEx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Judg.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The forms of judgement.  `μ` is the mode of a typing.  `b` is the flag of an equation: `true`
where the laws of threads and locks may be used. -/
inductive CJudg9BA (T : ThrModelD16 I) (𝓔 : CEffAlg9BA T) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l)
      (r : CTm9BA T Γ ξ l .reg)
      (P : CAssnD16 T Γ) (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyRD16 T.parts Γ l)
      (t : CTm9BA T Γ ξ l (.lab k))
      (M : LTyRD16 T.parts Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l)
      (r r' : CTm9BA T Γ ξ l .reg)
      (P : CAssnD16 T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyRD16 T.parts Γ l)
      (t t' : CTm9BA T Γ ξ l (.lab k)) (M : LTyRD16 T.parts Γ k)

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T}

/-- The safety clause of a judgement.  For an equation: both sides are valid. -/
def CJudg9BA.Safe : CJudg9BA T 𝓔 → Prop
  | .reg .part L r P _ => CValidReg9BA L r P
  | .reg .tot L r P _ => CValidRegT9BA L r P
  | .lab .part L t M => CValidLab9BA L t M
  | .lab .tot L t M => CValidLabT9BA L t M
  | .eqReg _ L r r' P => CValidReg9BA L r P ∧ CValidReg9BA L r' P
  | .eqLab _ L t t' M => CValidLab9BA L t M ∧ CValidLab9BA L t' M

/-- The effect clause of a judgement.  It does not depend on the mode.  An equation has none. -/
def CJudg9BA.Eff (Es : EffSemD16 I) : CJudg9BA T 𝓔 → Prop
  | .reg _ L r P ε => CEffReg9BA Es L r P (𝓔.fx ε)
  | .lab _ L t M => CEffLab9BA Es L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

/-- The meaning of a judgement, as far as it does not depend on an equality of thread trees. -/
def CJudg9BA.Valid (Es : EffSemD16 I) (j : CJudg9BA T 𝓔) : Prop := j.Safe ∧ j.Eff Es

/-! ## The safety clause in a safety relation (notes/concurrent/safety.md 3.1) -/

section SafeIn

variable {Sg : SpecsD16 I}

/-- The safety clause of a judgement in a moded safety relation: a typing is valid in the relation
of its mode.  For an equation: both sides are valid, in the relation of the partial mode. -/
def CJudg9BA.SafeIn (𝒮 : Safety.Moded T Sg) : CJudg9BA T 𝓔 → Prop
  | .reg μ L r P _ => (𝒮.rel μ).ValidReg L r P
  | .lab μ L t M => (𝒮.rel μ).ValidLab L t M
  | .eqReg _ L r r' P => (𝒮.rel .part).ValidReg L r P ∧ (𝒮.rel .part).ValidReg L r' P
  | .eqLab _ L t t' M => (𝒮.rel .part).ValidLab L t M ∧ (𝒮.rel .part).ValidLab L t' M

/-- **(SC)**: what is valid in the relation is valid in SC.  The meaning of an equation is read on
the SC machine, so a rule of equality uses its typing premises through this. -/
def Safety.Moded.ToSC (𝒮 : Safety.Moded T Sg) (𝓔 : CEffAlg9BA T) : Prop :=
  ∀ j : CJudg9BA T 𝓔, j.SafeIn 𝒮 → j.Safe

end SafeIn

end Ref

end SSA
