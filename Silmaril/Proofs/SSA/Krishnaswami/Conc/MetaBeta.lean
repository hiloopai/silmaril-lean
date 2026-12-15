module

public import Silmaril.SSA.Krishnaswami.Conc.MetaInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBeta.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

theorem LTyR.proof_substS_id : {l : S.LTy} → (L : LTyR I Γ l) → L.substS (Subst.id Γ) = L
  | _, .arr B P φ => congrArg (fun P => LTyR.arr B P φ) (Assn.ext fun δ => by
      show P.sat (I.substEnv (Subst.id Γ) δ.1, δ.2) = P.sat δ
      rw [I.substEnv_id])
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_id L)) (proof_substS_id M)
  | _, .top => rfl

theorem LTyR.proof_substS_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) : {l : S.LTy} →
    (L : LTyR I Γ l) → (L.wk (A := A)).substS (σ.cons v) = L.substS σ
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_wk_cons σ v L)) (proof_substS_wk_cons σ v M)
  | _, .top => rfl

theorem Subst.proof_wk_comp_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    (Subst.ofRen (Ren.wk (A := A))).comp (σ.cons v) = σ := by
  funext B x
  simp only [Subst.comp, Subst.ofRen, Tm.subst, Tm.up_pure]
  rfl

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CEffAlg.proof_subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε := by
  rw [𝓔.wk_eq, 𝓔.subst_subst, Subst.proof_wk_comp_cons]

section Short

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.proof_let_beta {A : S.Ty} {v : Tm S .pure Γ A} {r : CTm T (A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.let_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudg.subst] at h₁
  rw [LTyR.proof_substS_wk_cons, LTyR.proof_substS_id, CEffAlg.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v γ = T.parts.val v (T.parts.substEnv (Subst.id Γ) γ)
    rw [T.parts.substEnv_id]

theorem CDerOn.proof_prod_beta {A B : S.Ty} {v : Tm S .pure Γ A} {w : Tm S .pure Γ B}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    (((Subst.id Γ).cons v).cons w)
  simp only [CJudg.subst] at h₁
  rw [LTyR.proof_substS_wk_cons, LTyR.proof_substS_wk_cons, LTyR.proof_substS_id, CEffAlg.proof_subst_wk_cons,
    CEffAlg.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w' hw => ⟨?_, ?_⟩
  · show w' ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.pair v w) (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val v γ, T.parts.val w γ)
    rw [T.parts.substEnv_id]
    simp only [Model.val]

theorem CDerOn.proof_sum_beta_l {A B : S.Ty} {v : Tm S .pure Γ A} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').1.subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudg.subst] at h₁
  rw [LTyR.proof_substS_wk_cons, LTyR.proof_substS_id, CEffAlg.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.inl v) (T.parts.substEnv (Subst.id Γ) γ) = Sum.inl (T.parts.val v γ)
    rw [T.parts.substEnv_id]
    simp only [Model.val]

theorem CDerOn.proof_sum_beta_r {A B : S.Ty} {v : Tm S .pure Γ B} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').2.subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudg.subst] at h₁
  rw [LTyR.proof_substS_wk_cons, LTyR.proof_substS_id, CEffAlg.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.inr v) (T.parts.substEnv (Subst.id Γ) γ) = Sum.inr (T.parts.val v γ)
    rw [T.parts.substEnv_id]
    simp only [Model.val]

end Short

end Ref

end SSA
