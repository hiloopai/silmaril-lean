module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaGen.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem CDerOn.block_reg {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .subEffectReg (hS _ rfl) _ (.conseq (hS _ rfl) _
    (.narrowReg (hS _ rfl) _ (h.toMode_reg (hS _ rfl) hμ) hL) hP) hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem CDerOn.block_lab {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M₀ : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hM : SubD M₀ M) : CDerOn Sg 𝓔 Ax R (.lab μ L t M) :=
  .subLab (hS _ rfl) _ (.narrowLab (hS _ rfl) _ (h.toMode_lab (hS _ rfl) hμ) hL) hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem CDerOn.of_bot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .conseq (hS _ rfl) _ (.subEffectReg (hS _ rfl) _ (.bot (hS _ rfl) _) (𝓔.one_le _ _)) hP

/-- **Generation, for a region.**  `Γ | k : L ⊢ᵐ r : P ! ε` is the conclusion of the block of
structural rules after instances of the rule of the former of `r`, a rule of `R` with its premises
in `X`. -/
inductive GenReg (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (X : CJudg T 𝓔 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → Mode → LTyR T.parts Γ l → CTm T Γ ξ l .reg → CAssn T
    Γ → 𝓔.E Γ → Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup, `conseq` and
  `sub-effect`. -/
  | rule {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg}
      {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ} (c : CRuleD16) :
      R false c → c.isStr = false → CStep Sg 𝓔 Ax X c
      (.reg μ₀ L₀ r P₀ ε₀) → Mode.Below μ μ₀ → SubD L L₀ →
      P.Entails P₀ → 𝓔.le P ε₀ ε → GenReg Sg Ax R X μ L r P ε
  /-- `∨`, then `conseq`. -/
  | or {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P P₁ P₂ : CAssn T Γ} {ε : 𝓔.E Γ} :
      GenReg Sg Ax R X μ L r P₁ ε → GenReg Sg Ax R X μ L r P₂ ε → P.Entails (P₁.or P₂) →
      GenReg Sg Ax R X μ L r P ε
  /-- `∃`, then `conseq`. -/
  | ex {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {A : S.Ty}
      {P : CAssn T Γ} {P₀ : CAssn T (A :: Γ)} {ε : 𝓔.E Γ} :
      GenReg Sg Ax R X μ L.wk r.wkG P₀ (𝓔.wk ε) → P.Entails P₀.ex → GenReg Sg Ax R X μ L r P ε
  /-- `⊥`, then `sub-effect` and `conseq`. -/
  | bot {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ} {ε : 𝓔.E Γ} : P.Entails .bot → GenReg Sg Ax R X μ L r P ε

/-- **Generation, for a label term.**  `Γ | k : L ⊢ᵐ t : M` is the conclusion of the block of
structural rules after instances of the rule of the former of `t`. -/
inductive GenLab (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (X : CJudg T 𝓔 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l k : S.LTy} → Mode → LTyR T.parts Γ l → CTm T Γ ξ l (.lab k) →
    LTyR T.parts Γ k →
    Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup and `sub`. -/
  | rule {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)} {M M₀ : LTyR T.parts Γ k} (c : CRuleD16) :
      R false c → c.isStr = false → CStep Sg 𝓔 Ax X c
      (.lab μ₀ L₀ t M₀) → Mode.Below μ μ₀ → SubD L L₀ →
      SubD M₀ M → GenLab Sg Ax R X μ L t M
  /-- `meet`, then `sub`. -/
  | meet {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)}
      {M M₁ M₂ : LTyR T.parts Γ k} :
      GenLab Sg Ax R X μ L t M₁ → GenLab Sg Ax R X μ L t M₂ → SubD (M₁.meet M₂) M → GenLab Sg Ax R X μ L t M
  /-- `∃`, then `sub`. -/
  | ex {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)}
      {A : S.Ty} {M : LTyR T.parts Γ k} {M₀ : LTyR T.parts (A :: Γ) k} :
      GenLab Sg Ax R X μ L.wk t.wkG M₀ → SubD M₀.ex M → GenLab Sg Ax R X μ L t M

/-- Generation, for a judgement.  An equation is the conclusion of a rule of `R` with its
premises in `X`: the rules of equality are not rearranged. -/
def CJudg.Gen (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (X : CJudg T 𝓔 → Prop) :
    CJudg T 𝓔 → Prop
  | .reg μ L r P ε => GenReg Sg Ax R X μ L r P ε
  | .lab μ L t M => GenLab Sg Ax R X μ L t M
  | .eqReg b L r r' P => ∃ c, R b c ∧ CStep Sg 𝓔 Ax X c (.eqReg b L r r' P)
  | .eqLab b L t t' M => ∃ c, R b c ∧ CStep Sg 𝓔 Ax X c (.eqLab b L t t' M)

end Ref

end SSA.RunOrder
