module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaBeta.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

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

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CEffAlg.proof_subst_wk_cons {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.cons v) (𝓔.wk (A := A) ε) = 𝓔.subst σ ε := by
  rw [𝓔.wk_eq, 𝓔.subst_subst, Subst.wk_comp_cons]

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.proof_let_beta {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm T (A :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.let_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [CJudg.subst] at h₁
  erw [LTyR.proof_substS_wk_cons, LTyR.proof_substS_id, CEffAlg.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v.lg γ = T.parts.val v.lg (T.parts.substEnv (Subst.id Γ) γ)
    rw [T.parts.substEnv_id]

theorem CDerOn.proof_prod_beta {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {w : Tm S .pure ξ.ctx B}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    ((MSubst.one v).consC w)
  simp only [CJudg.subst] at h₁
  erw [LTyR.proof_substS_wk_cons, LTyR.proof_substS_wk_cons, LTyR.proof_substS_id, CEffAlg.proof_subst_wk_cons,
    CEffAlg.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w' hw => ⟨?_, ?_⟩
  · show w' ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.pair v w)) (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val v.lg γ, T.parts.val w.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, Interpretation.val]

theorem CDerOn.proof_sum_beta_l {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').1.subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [CJudg.subst] at h₁
  erw [LTyR.proof_substS_wk_cons, LTyR.proof_substS_id, CEffAlg.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.inl v)) (T.parts.substEnv (Subst.id Γ) γ) =
      Sum.inl (T.parts.val v.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, Interpretation.val]

theorem CDerOn.proof_sum_beta_r {A B : S.Ty} {v : Tm S .pure ξ.ctx B} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').2.subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [CJudg.subst] at h₁
  erw [LTyR.proof_substS_wk_cons, LTyR.proof_substS_id, CEffAlg.proof_subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.inr v)) (T.parts.substEnv (Subst.id Γ) γ) =
      Sum.inr (T.parts.val v.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, Interpretation.val]

end Short

end Ref

end SSA.Designated
