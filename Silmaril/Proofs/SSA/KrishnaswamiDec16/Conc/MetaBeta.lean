module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBeta.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S}

theorem LTyRD16.proof_substS_id : {l : S.LTy} → (L : LTyRD16 I Γ l) → L.substS (Subst.id Γ) = L
  | _, .arr B P φ => congrArg (fun P => LTyRD16.arr B P φ) (AssnD16.ext fun δ => by
      show P.sat (I.substEnv (Subst.id Γ) δ.1, δ.2) = P.sat δ
      rw [I.substEnv_id])
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_id L)) (proof_substS_id M)
  | _, .top => rfl

theorem LTyRD16.proof_substS_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) : {l : S.LTy} →
    (L : LTyRD16 I Γ l) → (L.wk (A := A)).substS (σ.cons v) = L.substS σ
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_wk_cons σ v L)) (proof_substS_wk_cons σ v M)
  | _, .top => rfl

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CEffAlgD16.proof_subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε := by
  rw [𝓔.wk_eq, 𝓔.subst_subst, Subst.wk_comp_cons]

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

theorem CDerOnD16.proof_let_beta {A : S.Ty} {v : Tm S .pure Γ A} {r : CTmD16 T (A :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.let_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudgD16.subst] at h₁
  rw [LTyRD16.proof_substS_wk_cons, LTyRD16.proof_substS_id, CEffAlgD16.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v γ = T.parts.val v (T.parts.substEnv (Subst.id Γ) γ)
    rw [T.parts.substEnv_id]

theorem CDerOnD16.proof_prod_beta {A B : S.Ty} {v : Tm S .pure Γ A} {w : Tm S .pure Γ B}
    {r : CTmD16 T (B :: A :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    (((Subst.id Γ).cons v).cons w)
  simp only [CJudgD16.subst] at h₁
  rw [LTyRD16.proof_substS_wk_cons, LTyRD16.proof_substS_wk_cons, LTyRD16.proof_substS_id, CEffAlgD16.proof_subst_wk_cons,
    CEffAlgD16.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w' hw => ⟨?_, ?_⟩
  · show w' ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.pair v w) (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val v γ, T.parts.val w γ)
    rw [T.parts.substEnv_id]
    simp only [ModelD16.val]

theorem CDerOnD16.proof_sum_beta_l {A B : S.Ty} {v : Tm S .pure Γ A} {r₁ : CTmD16 T (A :: Γ) l .reg}
    {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').1.subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudgD16.subst] at h₁
  rw [LTyRD16.proof_substS_wk_cons, LTyRD16.proof_substS_id, CEffAlgD16.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.inl v) (T.parts.substEnv (Subst.id Γ) γ) = Sum.inl (T.parts.val v γ)
    rw [T.parts.substEnv_id]
    simp only [ModelD16.val]

theorem CDerOnD16.proof_sum_beta_r {A B : S.Ty} {v : Tm S .pure Γ B} {r₁ : CTmD16 T (A :: Γ) l .reg}
    {r₂ : CTmD16 T (B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').2.subst_typing (hS _ rfl) hE hE' trivial
    ((Subst.id Γ).cons v)
  simp only [CJudgD16.subst] at h₁
  rw [LTyRD16.proof_substS_wk_cons, LTyRD16.proof_substS_id, CEffAlgD16.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (.inr v) (T.parts.substEnv (Subst.id Γ) γ) = Sum.inr (T.parts.val v γ)
    rw [T.parts.substEnv_id]
    simp only [ModelD16.val]

end Short

end Ref

end SSA
