module

public import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBeta.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

theorem CEffAlgRev.proof_subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε := by
  rw [𝓔.wk_eq, 𝓔.subst_subst, Subst.wk_comp_cons]

section Short

variable {R : CRuleRev → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

theorem CDerOnRev.proof_let_beta {A : S.Ty} {v : Tm S .pure Γ A} {r : CTm T (A :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.let_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudgRev.subst] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_id, CEffAlgRev.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v γ = T.parts.val v (T.parts.substEnv (Subst.id Γ) γ)
    rw [T.parts.substEnv_id]

theorem CDerOnRev.proof_prod_beta {A B : S.Ty} {v : Tm S .pure Γ A} {w : Tm S .pure Γ B}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    (((Subst.id Γ).cons v).cons w)
  simp only [CJudgRev.subst] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_wk_cons, LTyR.substS_id, CEffAlgRev.proof_subst_wk_cons,
    CEffAlgRev.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w' hw => ⟨?_, ?_⟩
  · show w' ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.pair v w) (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val v γ, T.parts.val w γ)
    rw [T.parts.substEnv_id]
    simp only [Model.val]

theorem CDerOnRev.proof_sum_beta_l {A B : S.Ty} {v : Tm S .pure Γ A} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').1.subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudgRev.subst] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_id, CEffAlgRev.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.inl v) (T.parts.substEnv (Subst.id Γ) γ) = Sum.inl (T.parts.val v γ)
    rw [T.parts.substEnv_id]
    simp only [Model.val]

theorem CDerOnRev.proof_sum_beta_r {A B : S.Ty} {v : Tm S .pure Γ B} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').2.subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudgRev.subst] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_id, CEffAlgRev.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.inr v) (T.parts.substEnv (Subst.id Γ) γ) = Sum.inr (T.parts.val v γ)
    rw [T.parts.substEnv_id]
    simp only [Model.val]

end Short

end Ref

end SSA
