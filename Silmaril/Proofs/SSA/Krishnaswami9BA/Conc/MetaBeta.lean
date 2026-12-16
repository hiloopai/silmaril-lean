module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBeta.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBeta.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem CEffAlg9BA.proof_subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε := by
  rw [𝓔.wk_eq, 𝓔.subst_subst, Subst.wk_comp_cons]

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

theorem CDerOn9BA.proof_let_beta {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm9BA T (A :: Γ) ξ.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.let_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [CJudg9BA.subst] at h₁
  erw [LTyRD16.substS_wk_cons, LTyRD16.substS_id, CEffAlg9BA.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v.lg γ = T.parts.val v.lg (T.parts.substEnv (Subst.id Γ) γ)
    rw [T.parts.substEnv_id]

theorem CDerOn9BA.proof_prod_beta {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {w : Tm S .pure ξ.ctx B}
    {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    ((MSubst.one v).consC w)
  simp only [CJudg9BA.subst] at h₁
  erw [LTyRD16.substS_wk_cons, LTyRD16.substS_wk_cons, LTyRD16.substS_id, CEffAlg9BA.proof_subst_wk_cons,
    CEffAlg9BA.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w' hw => ⟨?_, ?_⟩
  · show w' ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.pair v w)) (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val v.lg γ, T.parts.val w.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, ModelD16.val]

theorem CDerOn9BA.proof_sum_beta_l {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').1.subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [CJudg9BA.subst] at h₁
  erw [LTyRD16.substS_wk_cons, LTyRD16.substS_id, CEffAlg9BA.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.inl v)) (T.parts.substEnv (Subst.id Γ) γ) =
      Sum.inl (T.parts.val v.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, ModelD16.val]

theorem CDerOn9BA.proof_sum_beta_r {A B : S.Ty} {v : Tm S .pure ξ.ctx B} {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').2.subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [CJudg9BA.subst] at h₁
  erw [LTyRD16.substS_wk_cons, LTyRD16.substS_id, CEffAlg9BA.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.inr v)) (T.parts.substEnv (Subst.id Γ) γ) =
      Sum.inr (T.parts.val v.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, ModelD16.val]

end Short

end Ref

end SSA
