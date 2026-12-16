module

public import Silmaril.SSA.BaseStructure.Defs

/-!
# Substitution and freshness

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

variable {R : Rule → Prop} {Δ : Ctx S} {A B C : S.Ty}

theorem admissible_lift {σ : Subst Γ Δ} (hg : Admissible I R σ) :
    Admissible I R (σ.lift (A := A)) := by
  intro hc δ
  rw [I.substEnv_lift', supp_cons, hg hc]
  exact (supp_cons δ.1 δ.2).symm

theorem admissible_single (v : Tm S .pure Γ A) :
    Admissible I R ((Subst.id Γ).cons v) := by
  intro _ δ
  rw [I.substEnv_cons, I.substEnv_id, supp_cons_val]

theorem subst_fresh₂ (σ : Subst Γ Δ) (hs : ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ) :
    (Assn.fresh₂ : Assn I (B :: A :: Γ)).substS σ.lift.lift = Assn.fresh₂ := by
  apply Assn.ext
  intro δ
  apply Set.ext
  intro w
  change Disjoint (supp (𝔸 := 𝔸) (I.substEnv σ.lift.lift δ).2) (supp (I.substEnv σ.lift.lift δ).1.1) ↔
    Disjoint (supp (𝔸 := 𝔸) δ.2) (supp δ.1.1)
  rw [I.substEnv_lift', I.substEnv_lift', hs]

theorem subst_swap (P : Assn I (A :: B :: Γ)) (σ : Subst Γ Δ) :
    (P.ren Ren.swap).substS σ.lift.lift = (P.substS σ.lift.lift).ren Ren.swap := by
  rw [← Assn.substS_ofRen, ← Assn.substS_ofRen, Assn.substS_substS, Assn.substS_substS,
    Subst.swap_comp_lift]

theorem subst_skip (P : Assn I (A :: B :: Γ)) (σ : Subst Γ Δ) :
    (P.ren (Ren.wk (A := C)).lift.lift).substS σ.lift.lift.lift =
      (P.substS σ.lift.lift).ren Ren.wk.lift.lift := by
  rw [← Assn.substS_ofRen, ← Assn.substS_ofRen, Assn.substS_substS, Assn.substS_substS,
    ← Subst.lift_ofRen, ← Subst.lift_comp, Subst.wk_lift_comp_lift, Subst.lift_comp, Subst.lift_ofRen]

theorem subst_thr {l : S.LTy} {r : RTm I Γ l .reg} (ht : r.Thr) (σ : Subst Γ Δ) :
    (r.subst σ).Thr := by
  intro δ
  rw [RTm.den_subst]
  exact ht _

theorem subst_valEq {v v' : Tm S .pure Γ A} (h : I.ValEq v v') (σ : Subst Γ Δ) :
    I.ValEq (v.subst σ) (v'.subst σ) := by
  intro δ
  rw [I.val_subst, I.val_subst]
  exact h _

theorem subst_room {P : Assn I Γ} {Q : Assn I (A :: Γ)} (h : P.Room Q) (σ : Subst Γ Δ) :
    (P.substS σ).Room (Q.substS σ.lift) := by
  intro δ p hp g x hj
  obtain ⟨a, q, hq, hy⟩ := h (I.substEnv σ δ) p hp g x hj
  refine ⟨a, q, ?_, hy⟩
  change q ∈ Q.sat (I.substEnv σ.lift (δ, a))
  rwa [I.substEnv_lift]

theorem subst_noChoice {Q : Assn I (A :: B :: Γ)} (h : NoChoice Q) (σ : Subst Γ Δ) :
    NoChoice (Q.substS σ.lift.lift) := by
  constructor
  · intro δ a a' q q' hq hq'
    change q ∈ Q.sat (I.substEnv σ.lift.lift (δ, a)) at hq
    change q' ∈ Q.sat (I.substEnv σ.lift.lift (δ, a')) at hq'
    rw [I.substEnv_lift] at hq hq'
    exact h.heap _ _ _ _ _ hq hq'
  · intro δ
    rw [RTm.fam_substS]
    exact h.val _

theorem map_pred (g : EffectSubst 𝓔) (π : Pred) (σ : Subst Γ Δ) (ε : 𝓔.E Γ) :
    𝓔.pred π (g.map σ ε) ↔ 𝓔.pred π ε := by
  have h := congrArg (fun φ : Fx => φ.has π) (g.fx σ ε)
  cases π <;> exact iff_of_eq h

end SSA.BaseStructure.Proofs
