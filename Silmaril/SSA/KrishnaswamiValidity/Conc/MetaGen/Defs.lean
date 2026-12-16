module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaGen.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- (F1): `≤` is kept by weakening. -/
theorem Graded.CEffAlg.le_wk {A : S.Ty} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le (P.wk (A := A)) (𝓔.wk ε) (𝓔.wk ε') := by
  rw [AssnD16.wk_eq_ren, ← AssnD16.substS_ofRen, 𝓔.wk_eq, 𝓔.wk_eq]
  exact 𝓔.le_subst _ h

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem Graded.CDerOn.block_reg {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P P₀ : CAssnD16 T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubDD16 L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .subEffectReg (hS _ rfl) _ (.conseq (hS _ rfl) _
    (.narrowReg (hS _ rfl) _ (h.toMode_reg (hS _ rfl) hμ) hL) hP) hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem Graded.CDerOn.block_lab {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M M₀ : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubDD16 L L₀)
    (hM : SubDD16 M₀ M) : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M) :=
  .subLab (hS _ rfl) _ (.narrowLab (hS _ rfl) _ (h.toMode_lab (hS _ rfl) hμ) hL) hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem Graded.CDerOn.of_bot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c) {μ : Mode}
    {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .conseq (hS _ rfl) _ (.subEffectReg (hS _ rfl) _ (.bot (hS _ rfl) _) (𝓔.one_le _ _)) hP

/-- **Generation, for a region.**  `Γ | k : L ⊢ᵐ r : P ! ε` is the conclusion of the block of
structural rules after instances of the rule of the former of `r`, a rule of `R` with its premises
in `X`. -/
inductive Graded.GenReg (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (X : Graded.CJudg T 𝓔 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → Mode → LTyRD16 T.parts Γ l → CTm9BA T Γ ξ l .reg → CAssnD16 T
    Γ → 𝓔.E Γ → Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup, `conseq` and
  `sub-effect`. -/
  | rule {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyRD16 T.parts Γ l}
      {r : CTm9BA T Γ ξ l .reg}
      {P P₀ : CAssnD16 T Γ} {ε ε₀ : 𝓔.E Γ} (c : CRuleD16) :
      R false c → c.isStr = false → Graded.CStep Sg 𝓔 Ax X c
      (.reg μ₀ L₀ r P₀ ε₀) → Mode.Below μ μ₀ → SubDD16 L L₀ →
      P.Entails P₀ → 𝓔.le P ε₀ ε → Graded.GenReg Sg Ax R X μ L r P ε
  /-- `∨`, then `conseq`. -/
  | or {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg}
      {P P₁ P₂ : CAssnD16 T Γ} {ε : 𝓔.E Γ} :
      Graded.GenReg Sg Ax R X μ L r P₁ ε → Graded.GenReg Sg Ax R X μ L r P₂ ε → P.Entails (P₁.or P₂) →
      Graded.GenReg Sg Ax R X μ L r P ε
  /-- `∃`, then `conseq`. -/
  | ex {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg}
      {A : S.Ty}
      {P : CAssnD16 T Γ} {P₀ : CAssnD16 T (A :: Γ)} {ε : 𝓔.E Γ} :
      Graded.GenReg Sg Ax R X μ L.wk r.wkG P₀ (𝓔.wk ε) → P.Entails P₀.ex → Graded.GenReg Sg Ax R X μ L r P ε
  /-- `⊥`, then `sub-effect` and `conseq`. -/
  | bot {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l}
      {r : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} : P.Entails .bot → Graded.GenReg Sg Ax R X μ L r P ε

/-- **Generation, for a label term.**  `Γ | k : L ⊢ᵐ t : M` is the conclusion of the block of
structural rules after instances of the rule of the former of `t`. -/
inductive Graded.GenLab (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (X : Graded.CJudg T 𝓔 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l k : S.LTy} → Mode → LTyRD16 T.parts Γ l → CTm9BA T Γ ξ l (.lab k) →
    LTyRD16 T.parts Γ k →
    Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup and `sub`. -/
  | rule {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyRD16 T.parts Γ l}
      {t : CTm9BA T Γ ξ l (.lab k)} {M M₀ : LTyRD16 T.parts Γ k} (c : CRuleD16) :
      R false c → c.isStr = false → Graded.CStep Sg 𝓔 Ax X c
      (.lab μ₀ L₀ t M₀) → Mode.Below μ μ₀ → SubDD16 L L₀ →
      SubDD16 M₀ M → Graded.GenLab Sg Ax R X μ L t M
  /-- `meet`, then `sub`. -/
  | meet {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l}
      {t : CTm9BA T Γ ξ l (.lab k)}
      {M M₁ M₂ : LTyRD16 T.parts Γ k} :
      Graded.GenLab Sg Ax R X μ L t M₁ → Graded.GenLab Sg Ax R X μ L t M₂ → SubDD16 (M₁.meet M₂) M → Graded.GenLab Sg Ax R X μ L t M
  /-- `∃`, then `sub`. -/
  | ex {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l}
      {t : CTm9BA T Γ ξ l (.lab k)}
      {A : S.Ty} {M : LTyRD16 T.parts Γ k} {M₀ : LTyRD16 T.parts (A :: Γ) k} :
      Graded.GenLab Sg Ax R X μ L.wk t.wkG M₀ → SubDD16 M₀.ex M → Graded.GenLab Sg Ax R X μ L t M

/-- Generation, for a judgement.  An equation is the conclusion of a rule of `R` with its
premises in `X`: the rules of equality are not rearranged. -/
def Graded.CJudg.Gen (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (X : Graded.CJudg T 𝓔 → Prop) :
    Graded.CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Graded.GenReg Sg Ax R X μ L r P ε
  | .lab μ L t M => Graded.GenLab Sg Ax R X μ L t M
  | .eqReg b L r r' P => ∃ c, R b c ∧ Graded.CStep Sg 𝓔 Ax X c (.eqReg b L r r' P)
  | .eqLab b L t t' M => ∃ c, R b c ∧ Graded.CStep Sg 𝓔 Ax X c (.eqLab b L t t' M)

end Ref

end SSA
