module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaInv.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaBeta.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaBeta.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

section Short

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.proof_let_beta {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm T (A :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.let_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [Vff77e904.Ref.CJudg.subst, MSubst.one, MSubst.consC, MSubst.id_all] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_id, Vff77e904.Ref.CEffAlg.subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v.lg γ = T.parts.val v.lg (T.parts.substEnv (Subst.id Γ) γ)
    rw [T.parts.substEnv_id]

theorem CDerOn.proof_prod_beta {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {w : Tm S .pure ξ.ctx B}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.letpair (.pair v w) r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₂ v w) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    ((MSubst.one v).consC w)
  simp only [Vff77e904.Ref.CJudg.subst, MSubst.one, MSubst.consC, MSubst.id_all] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_wk_cons, LTyR.substS_id, Vff77e904.Ref.CEffAlg.subst_wk_cons,
    Vff77e904.Ref.CEffAlg.subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w' hw => ⟨?_, ?_⟩
  · show w' ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.pair v w)) (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val v.lg γ, T.parts.val w.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, Interpretation.val]

theorem CDerOn.proof_sum_beta_l {A B : S.Ty} {v : Tm S .pure ξ.ctx A} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.case (.inl v) r₁ r₂) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r₁.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').1.subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [Vff77e904.Ref.CJudg.subst, MSubst.one, MSubst.consC, MSubst.id_all] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_id, Vff77e904.Ref.CEffAlg.subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.inl v)) (T.parts.substEnv (Subst.id Γ) γ) =
      Sum.inl (T.parts.val v.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, Interpretation.val]

theorem CDerOn.proof_sum_beta_r {A B : S.Ty} {v : Tm S .pure ξ.ctx B} {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.case (.inr v) r₁ r₂) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r₂.subst₁ v) P ε) := by
  have h₁ := (h.case_inv hS hI hE hE').2.subst_typing (hS _ rfl) hE hE' trivial
    (MSubst.one v)
  simp only [Vff77e904.Ref.CJudg.subst, MSubst.one, MSubst.consC, MSubst.id_all] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_id, Vff77e904.Ref.CEffAlg.subst_wk_cons, 𝓔.subst_id] at h₁
  refine .conseq (hS _ rfl) _ h₁ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val (Tm.lg (.inr v)) (T.parts.substEnv (Subst.id Γ) γ) =
      Sum.inr (T.parts.val v.lg γ)
    rw [T.parts.substEnv_id]
    simp only [Tm.lg, Tm.ren, Interpretation.val]

end Short

end Ref

end SSA.Va743ddf4
