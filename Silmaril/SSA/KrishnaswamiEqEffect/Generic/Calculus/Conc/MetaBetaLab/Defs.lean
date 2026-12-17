module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaBetaLab.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaBetaLab.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

/-- The join calculation from Krishnaswami’s adjacent `MetaEff.lean`. -/
theorem CEffAlg.fx_join_eq (𝓔 : CEffAlg T) {Γ : Ctx S} (ε ε' : 𝓔.E Γ) : 𝓔.fx (𝓔.join ε ε') = (𝓔.fx ε).both (𝓔.fx ε') := by
  show Fx.mk _ _ _ = Fx.mk _ _ _
  congr 1 <;> exact propext ⟨𝓔.pred_join _ _ _, fun h => 𝓔.pred_join_mk _ _ _ h.1 h.2⟩

def FstInv (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fst u, M => ∃ M₂, CDerOn 𝒪 𝓔 Ax R (.lab μ L u (.prod M M₂))
  | _, _, _ => True

def SndInv (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .snd u, M => ∃ M₁, CDerOn 𝒪 𝓔 Ax R (.lab μ L u (.prod M₁ M))
  | _, _, _ => True

def PairInv (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .pair t s, .prod M₁ M₂ =>
      CDerOn 𝒪 𝓔 Ax R (.lab μ L t M₁) ∧ CDerOn 𝒪 𝓔 Ax R (.lab μ L s M₂)
  | _, _, _ => True

def LamBeta (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ (v : Tm S .pure ξ.ctx A) (Q : CAssn T Γ),
      Q.Entails (P.subst v.lg) →
      ∃ ε : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) Q ε) ∧ (𝓔.fx ε).le φ
  | _, _, _ => True

def SletBeta (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .slet t s, K => CDerOn 𝒪 𝓔 Ax R (.lab μ L (s.ssubst t) K)
  | _, _, _ => True

def FixBeta (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fix s t, M => CDerOn 𝒪 𝓔 Ax R (.lab .part L (t.ssubst (.pair s (.fix s t))) M)
  | _, _, _ => True

end Ref

end SSA.Va743ddf4
