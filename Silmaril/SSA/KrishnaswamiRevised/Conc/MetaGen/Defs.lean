module

public import Silmaril.SSA.Krishnaswami.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaGen.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- The structural rules: the rules that are not the rule of a former. -/
def CRuleRev.isStr : CRuleRev → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .frameLab | .exLab | .conseq | .narrowReg | .or
  | .bot | .frameReg | .exReg | .forgetReg | .subEffectReg | .thenReg | .thenLab | .roInv
  | .eqEffectReg | .eqEffectLab => true
  | _ => false

/-- The structural rules of the block of (S6): all but `frame`, `then` and `ro-inv`. -/
def CRuleRev.isGen : CRuleRev → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .exLab | .conseq | .narrowReg | .or | .bot | .exReg
  | .forgetReg | .subEffectReg => true
  | _ => false

/-- **Generation, for a region.**  `Γ | k : L ⊢ᵐ r : P ! ε` is the conclusion of the block of
structural rules after instances of the rule of the former of `r`, a rule of `R` with its premises
in `X`. -/
inductive GenRegRev (Sg : Specs I) (Ax : CAx T) (R : CRuleRev → Prop) (X : CJudgRev T 𝓔 → Prop) :
    {Γ : Ctx S} → {l : S.LTy} → Mode → LTyR T.parts Γ l → CTm T Γ l .reg → CAssn T Γ → 𝓔.E Γ → Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup, `conseq` and
  `sub-effect`. -/
  | rule {Γ : Ctx S} {l : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ} (c : CRuleRev) :
      R c → c.isStr = false → CStepRev Sg 𝓔 Ax X c (.reg μ₀ L₀ r P₀ ε₀) → Mode.Below μ μ₀ → SubDRev L L₀ →
      P.Entails P₀ → 𝓔.le P ε₀ ε → GenRegRev Sg Ax R X μ L r P ε
  /-- `∨`, then `conseq`. -/
  | or {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P P₁ P₂ : CAssn T Γ} {ε : 𝓔.E Γ} :
      GenRegRev Sg Ax R X μ L r P₁ ε → GenRegRev Sg Ax R X μ L r P₂ ε → P.Entails (P₁.or P₂) →
      GenRegRev Sg Ax R X μ L r P ε
  /-- `∃`, then `conseq`. -/
  | ex {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {A : S.Ty}
      {P : CAssn T Γ} {P₀ : CAssn T (A :: Γ)} {ε : 𝓔.E Γ} :
      GenRegRev Sg Ax R X μ L.wk r.wk P₀ (𝓔.wk ε) → P.Entails P₀.ex → GenRegRev Sg Ax R X μ L r P ε
  /-- `⊥`, then `sub-effect` and `conseq`. -/
  | bot {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P : CAssn T Γ} {ε : 𝓔.E Γ} : P.Entails .bot → GenRegRev Sg Ax R X μ L r P ε

/-- **Generation, for a label term.**  `Γ | k : L ⊢ᵐ t : M` is the conclusion of the block of
structural rules after instances of the rule of the former of `t`. -/
inductive GenLabRev (Sg : Specs I) (Ax : CAx T) (R : CRuleRev → Prop) (X : CJudgRev T 𝓔 → Prop) :
    {Γ : Ctx S} → {l k : S.LTy} → Mode → LTyR T.parts Γ l → CTm T Γ l (.lab k) → LTyR T.parts Γ k →
    Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup and `sub`. -/
  | rule {Γ : Ctx S} {l k : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR T.parts Γ l}
      {t : CTm T Γ l (.lab k)} {M M₀ : LTyR T.parts Γ k} (c : CRuleRev) :
      R c → c.isStr = false → CStepRev Sg 𝓔 Ax X c (.lab μ₀ L₀ t M₀) → Mode.Below μ μ₀ → SubDRev L L₀ →
      SubDRev M₀ M → GenLabRev Sg Ax R X μ L t M
  /-- `meet`, then `sub`. -/
  | meet {Γ : Ctx S} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)}
      {M M₁ M₂ : LTyR T.parts Γ k} :
      GenLabRev Sg Ax R X μ L t M₁ → GenLabRev Sg Ax R X μ L t M₂ → SubDRev (M₁.meet M₂) M → GenLabRev Sg Ax R X μ L t M
  /-- `∃`, then `sub`. -/
  | ex {Γ : Ctx S} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)}
      {A : S.Ty} {M : LTyR T.parts Γ k} {M₀ : LTyR T.parts (A :: Γ) k} :
      GenLabRev Sg Ax R X μ L.wk t.wk M₀ → SubDRev M₀.ex M → GenLabRev Sg Ax R X μ L t M

/-- Generation, for a judgement.  An equation is the conclusion of a rule of `R` with its
premises in `X`: the rules of equality are not rearranged. -/
def CJudgRev.Gen (Sg : Specs I) (Ax : CAx T) (R : CRuleRev → Prop) (X : CJudgRev T 𝓔 → Prop) :
    CJudgRev T 𝓔 → Prop
  | .reg μ L r P ε => GenRegRev Sg Ax R X μ L r P ε
  | .lab μ L t M => GenLabRev Sg Ax R X μ L t M
  | .eqReg b L r r' P => ∃ c, R c ∧ CStepRev Sg 𝓔 Ax X c (.eqReg b L r r' P)
  | .eqLab b L t t' M => ∃ c, R c ∧ CStepRev Sg 𝓔 Ax X c (.eqLab b L t t' M)

variable {R : CRuleRev → Prop}

/-- All the rules but `ro-inv` and `eq-effect`: the largest set of rules that (S6) is about. -/
def CRuleRev.NoRoInv (c : CRuleRev) : Prop := c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

end Ref

end SSA
