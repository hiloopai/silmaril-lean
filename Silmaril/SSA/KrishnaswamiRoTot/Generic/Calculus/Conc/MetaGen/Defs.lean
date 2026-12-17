module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaGen.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaGen.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

/-- The structural rules: the rules that are not the rule of a former. -/
def CRule.isStr : CRule → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .frameLab | .exLab | .conseq | .narrowReg | .or
  | .bot | .frameReg | .exReg | .forgetReg | .subEffectReg | .thenReg | .thenLab | .roInv
  | .roInvTot | .eqEffectReg | .eqEffectLab => true
  | _ => false

/-- All the rules but `ro-inv`, `ro-inv↓` and `eq-effect`: the largest set of rules that (S6) is
about. -/
def CRule.NoRoInv (c : CRule) : Prop :=
  c ≠ .roInv ∧ c ≠ .roInvTot ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

inductive GenReg (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRule → Prop) (X : CJudg T 𝓔 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → Mode → LTyR T.parts Γ l → CTm T Γ ξ l .reg → CAssn T
    Γ → 𝓔.E Γ → Prop
  | rule {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg}
      {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ} (c : CRule) :
      R false c → c.isStr = false → CStep 𝒪 𝓔 Ax X c false
      (.reg μ₀ L₀ r P₀ ε₀) → Mode.Below μ μ₀ → SubD L L₀ →
      P.Entails P₀ → 𝓔.le P ε₀ ε → GenReg 𝒪 Ax R X μ L r P ε
  | or {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P P₁ P₂ : CAssn T Γ} {ε : 𝓔.E Γ} :
      GenReg 𝒪 Ax R X μ L r P₁ ε → GenReg 𝒪 Ax R X μ L r P₂ ε → P.Entails (P₁.or P₂) →
      GenReg 𝒪 Ax R X μ L r P ε
  | ex {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {A : S.Ty}
      {P : CAssn T Γ} {P₀ : CAssn T (A :: Γ)} {ε : 𝓔.E Γ} :
      GenReg 𝒪 Ax R X μ L.wk r.wkG P₀ (𝓔.wk ε) → P.Entails P₀.ex → GenReg 𝒪 Ax R X μ L r P ε
  | bot {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ} {ε : 𝓔.E Γ} : P.Entails .bot → GenReg 𝒪 Ax R X μ L r P ε

inductive GenLab (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRule → Prop) (X : CJudg T 𝓔 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l k : S.LTy} → Mode → LTyR T.parts Γ l → CTm T Γ ξ l (.lab k) →
    LTyR T.parts Γ k →
    Prop
  | rule {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)} {M M₀ : LTyR T.parts Γ k} (c : CRule) :
      R false c → c.isStr = false → CStep 𝒪 𝓔 Ax X c false
      (.lab μ₀ L₀ t M₀) → Mode.Below μ μ₀ → SubD L L₀ →
      SubD M₀ M → GenLab 𝒪 Ax R X μ L t M
  | meet {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)}
      {M M₁ M₂ : LTyR T.parts Γ k} :
      GenLab 𝒪 Ax R X μ L t M₁ → GenLab 𝒪 Ax R X μ L t M₂ → SubD (M₁.meet M₂) M → GenLab 𝒪 Ax R X μ L t M
  | ex {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)}
      {A : S.Ty} {M : LTyR T.parts Γ k} {M₀ : LTyR T.parts (A :: Γ) k} :
      GenLab 𝒪 Ax R X μ L.wk t.wkG M₀ → SubD M₀.ex M → GenLab 𝒪 Ax R X μ L t M

def CJudg.Gen (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRule → Prop) (X : CJudg T 𝓔 → Prop) :
    CJudg T 𝓔 → Prop
  | .reg μ L r P ε => GenReg 𝒪 Ax R X μ L r P ε
  | .lab μ L t M => GenLab 𝒪 Ax R X μ L t M
  | .eqReg b L r r' P => ∃ c, R b c ∧ CStep 𝒪 𝓔 Ax X c b (.eqReg b L r r' P)
  | .eqLab b L t t' M => ∃ c, R b c ∧ CStep 𝒪 𝓔 Ax X c b (.eqLab b L t t' M)

end Ref

end SSA.V029ee33c
