module

public import Silmaril.SSA.BasePreservation.BindBeta.Defs

/-! Pull a typing back along a section, restricted to the graph of the actual arguments. -/

public section

namespace SSA.BasePreservation.BindBeta.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Escape AddressTest

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg}
  {μ : Mode} {ε : Fx} {σ τ : Subst Γ Δ} {ι : Subst Δ Γ} {D : Assn (model N) Δ}

/-- Restoring the caller's exits only requires agreement on the enabled inputs. -/
private theorem exit (h : ∀ δ, (D.sat δ).Nonempty →
    (model N).substEnv σ δ = (model N).substEnv τ δ) :
    SubD (L.substS τ) ((L.substS σ).star ((CallDomain.enabled D).and .emp)) := by
  induction L with
  | top => exact .top
  | prod _ _ ih ik => exact .prod ih ik
  | arr A Q φ =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨δ, x⟩ w ⟨p, _, hp, ⟨hd, rfl⟩, j⟩
    rw [join_func j (join_emp p)]
    change p ∈ Q.sat ((model N).substEnv τ δ, x)
    rw [← h δ hd]
    exact hp

theorem graph (d : Proven (.reg μ L r P ε)) (inv : σ.comp ι = Subst.id Γ)
    (hp : D.Entails (P.substS τ))
    (hg : ∀ δ, (D.sat δ).Nonempty → (model N).substEnv ι ((model N).substEnv τ δ) = δ) :
    Proven (.reg μ (L.substS τ) (r.subst σ) D ε) := by
  let U := (CallDomain.enabled D).and .emp
  have same (δ : (model N).env Δ) (hn : (D.sat δ).Nonempty) :
      (model N).substEnv σ δ = (model N).substEnv τ δ := by
    conv_lhs => rw [← hg δ hn, ← Model.substEnv_comp, inv, Model.substEnv_id]
  have covered : Within 0 σ U := (within_zero_iff (U := U) (fun _ _ h => h.2)).mpr (by
    intro δ h
    rw [same δ h.1]
    have sub := supp_substEnv ι ((model N).substEnv τ δ)
    rwa [hg δ h.1] at sub)
  refine .conseq (.narrowReg (transport d σ covered) (exit same)) ?_
  intro δ w hw
  refine ⟨w, emp, ?_, ⟨⟨w, hw⟩, rfl⟩, join_emp w⟩
  change w ∈ P.sat ((model N).substEnv σ δ)
  rw [same δ ⟨w, hw⟩]
  exact hp δ hw

variable {A B : sig.Ty} {v : Tm sig .pure Γ A} {w : Tm sig .pure Γ B}

theorem one {σ : Subst Γ (A :: Γ)} (d : Proven (.reg μ L r P ε))
    (h : σ.comp ((Subst.id Γ).cons v) = Subst.id Γ) :
    Proven (.reg μ L.wk (r.subst σ) (P.wk.and (Assn.eqTop v)) ε) := by
  rw [LTyR.wk_eq_ren, ← LTyR.substS_ofRen]
  refine graph d h ?_ ?_
  · rw [Assn.substS_ofRen, ← Assn.wk_eq_ren]
    exact fun _ _ a => a.1
  · rintro ⟨γ, x⟩ ⟨_, _, hx⟩
    change x = (model N).val v γ at hx
    rw [Model.substEnv_ofRen, Model.renEnv_wk, Model.substEnv_cons, Model.substEnv_id, hx]

theorem two {σ : Subst Γ (B :: A :: Γ)} (d : Proven (.reg μ L r P ε))
    (h : σ.comp (((Subst.id Γ).cons v).cons w) = Subst.id Γ) :
    Proven (.reg μ L.wk.wk (r.subst σ) (P.wk.wk.and (Assn.pairTop (.pair v w))) ε) := by
  rw [LTyR.wk_eq_ren, ← LTyR.substS_ofRen, LTyR.wk_eq_ren, ← LTyR.substS_ofRen, subst_type_comp]
  refine graph d h ?_ ?_
  · rw [← Assn.substS_substS, Assn.substS_ofRen, Assn.substS_ofRen, ← Assn.wk_eq_ren, ← Assn.wk_eq_ren]
    exact fun _ _ a => a.1
  · rintro ⟨⟨γ, x⟩, y⟩ ⟨_, _, hx⟩
    change (model N).val (.pair v w) γ = (x, y) at hx
    simp only [Model.val, Prod.mk.injEq] at hx
    rw [Model.substEnv_comp, Model.substEnv_ofRen, Model.substEnv_ofRen, Model.renEnv_wk, Model.renEnv_wk,
      Model.substEnv_cons, Model.substEnv_cons, Model.substEnv_id, hx.1, hx.2]

end SSA.BasePreservation.BindBeta.Proofs
