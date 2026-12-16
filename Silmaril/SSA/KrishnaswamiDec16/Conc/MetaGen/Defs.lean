module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaGen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

theorem AssnD16.Entails.refl (P : AssnD16 I Γ) : P.Entails P := fun _ _ h => h

theorem AssnD16.Entails.trans {P Q R : AssnD16 I Γ} (h : P.Entails Q) (h' : Q.Entails R) : P.Entails R :=
  fun γ _ hw => h' γ (h γ hw)

theorem AssnD16.Entails.wk {A : S.Ty} {P Q : AssnD16 I Γ} (h : P.Entails Q) :
    (P.wk (A := A)).Entails Q.wk :=
  fun γ _ hw => h γ.1 hw

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- The structural rules: the rules that are not the rule of a former. -/
def CRuleD16.isStr : CRuleD16 → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .frameLab | .exLab | .conseq | .narrowReg | .or
  | .bot | .frameReg | .exReg | .forgetReg | .subEffectReg | .thenReg | .thenLab | .roInv
  | .eqEffectReg | .eqEffectLab => true
  | _ => false

/-- **Generation, for a region.**  `Γ | k : L ⊢ᵐ r : P ! ε` is the conclusion of the block of
structural rules after instances of the rule of the former of `r`, a rule of `R` with its premises
in `X`. -/
inductive GenRegD16 (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (X : CJudgD16 T 𝓔 → Prop) :
    {Γ : Ctx S} → {l : S.LTy} → Mode → LTyRD16 T.parts Γ l → CTmD16 T Γ l .reg → CAssnD16 T Γ → 𝓔.E Γ → Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup, `conseq` and
  `sub-effect`. -/
  | rule {Γ : Ctx S} {l : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
      {P P₀ : CAssnD16 T Γ} {ε ε₀ : 𝓔.E Γ} (c : CRuleD16) :
      R false c → c.isStr = false → CStepD16 Sg 𝓔 Ax X c
      (.reg μ₀ L₀ r P₀ ε₀) → Mode.Below μ μ₀ → SubDD16 L L₀ →
      P.Entails P₀ → 𝓔.le P ε₀ ε → GenRegD16 Sg Ax R X μ L r P ε
  /-- `∨`, then `conseq`. -/
  | or {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
      {P P₁ P₂ : CAssnD16 T Γ} {ε : 𝓔.E Γ} :
      GenRegD16 Sg Ax R X μ L r P₁ ε → GenRegD16 Sg Ax R X μ L r P₂ ε → P.Entails (P₁.or P₂) →
      GenRegD16 Sg Ax R X μ L r P ε
  /-- `∃`, then `conseq`. -/
  | ex {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {A : S.Ty}
      {P : CAssnD16 T Γ} {P₀ : CAssnD16 T (A :: Γ)} {ε : 𝓔.E Γ} :
      GenRegD16 Sg Ax R X μ L.wk r.wk P₀ (𝓔.wk ε) → P.Entails P₀.ex → GenRegD16 Sg Ax R X μ L r P ε
  /-- `⊥`, then `sub-effect` and `conseq`. -/
  | bot {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} : P.Entails .bot → GenRegD16 Sg Ax R X μ L r P ε

/-- **Generation, for a label term.**  `Γ | k : L ⊢ᵐ t : M` is the conclusion of the block of
structural rules after instances of the rule of the former of `t`. -/
inductive GenLabD16 (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (X : CJudgD16 T 𝓔 → Prop) :
    {Γ : Ctx S} → {l k : S.LTy} → Mode → LTyRD16 T.parts Γ l → CTmD16 T Γ l (.lab k) → LTyRD16 T.parts Γ k →
    Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup and `sub`. -/
  | rule {Γ : Ctx S} {l k : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyRD16 T.parts Γ l}
      {t : CTmD16 T Γ l (.lab k)} {M M₀ : LTyRD16 T.parts Γ k} (c : CRuleD16) :
      R false c → c.isStr = false → CStepD16 Sg 𝓔 Ax X c
      (.lab μ₀ L₀ t M₀) → Mode.Below μ μ₀ → SubDD16 L L₀ →
      SubDD16 M₀ M → GenLabD16 Sg Ax R X μ L t M
  /-- `meet`, then `sub`. -/
  | meet {Γ : Ctx S} {l k : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)}
      {M M₁ M₂ : LTyRD16 T.parts Γ k} :
      GenLabD16 Sg Ax R X μ L t M₁ → GenLabD16 Sg Ax R X μ L t M₂ → SubDD16 (M₁.meet M₂) M → GenLabD16 Sg Ax R X μ L t M
  /-- `∃`, then `sub`. -/
  | ex {Γ : Ctx S} {l k : S.LTy} {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)}
      {A : S.Ty} {M : LTyRD16 T.parts Γ k} {M₀ : LTyRD16 T.parts (A :: Γ) k} :
      GenLabD16 Sg Ax R X μ L.wk t.wk M₀ → SubDD16 M₀.ex M → GenLabD16 Sg Ax R X μ L t M

/-- Generation, for a judgement.  An equation is the conclusion of a rule of `R` with its
premises in `X`: the rules of equality are not rearranged. -/
def CJudgD16.Gen (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (X : CJudgD16 T 𝓔 → Prop) :
    CJudgD16 T 𝓔 → Prop
  | .reg μ L r P ε => GenRegD16 Sg Ax R X μ L r P ε
  | .lab μ L t M => GenLabD16 Sg Ax R X μ L t M
  | .eqReg b L r r' P => ∃ c, R b c ∧ CStepD16 Sg 𝓔 Ax X c (.eqReg b L r r' P)
  | .eqLab b L t t' M => ∃ c, R b c ∧ CStepD16 Sg 𝓔 Ax X c (.eqLab b L t t' M)

variable {R : Bool → CRuleD16 → Prop}

/-- All the rules but `ro-inv` and `eq-effect`: the largest set of rules that (S6) is about. -/
def CRuleD16.NoRoInv (c : CRuleD16) : Prop := c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

end Ref

end SSA
