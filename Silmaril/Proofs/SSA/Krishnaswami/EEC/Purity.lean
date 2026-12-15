module

public import Silmaril.SSA.Krishnaswami.EEC.Purity.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Purity.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace EEC

namespace Interp

open Model (Pres)

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

theorem proof_pres_interpD : {Γ : Ctx S} → {Δ : Stoup S} → {Q : CTy S.Base} → (t : Cmp S Γ Δ Q) →
    t.isPure = true → Pres (I.stpCodeD Δ) (I.codeD Q) (I.interpC t)
  | _, _, _, .let_ v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpD t h.2).reidx _
  | _, _, _, .letpair v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact ((proof_pres_interpD t h.2).reidx _).reidx _
  | _, _, _, .case v t₁ t₂, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.lift_case _ (proof_pres_interpD t₁ h.1.2) (proof_pres_interpD t₂ h.2)
  | _, _, _, .abort v, h => Pres.of_zero (I.interpV v) _
  | _, _, _, .stoup, h => by
    rw [interpC]
    exact Pres.id _ _
  | _, _, _, .lapp v t, h => by simp [Cmp.isPure] at h
  | _, _, _, .slet t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpD t h.1).comp (proof_pres_interpD u h.2)
  | _, _, _, .star, h => by
    rw [interpC]
    exact Pres.id _ _
  | _, _, _, .letstar t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpD t h.1).comp (proof_pres_interpD u h.2)
  | _, _, _, .tens v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpD t h.2).comp (Pres.inn _)
  | _, _, _, .lettens t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpD t h.1).comp (proof_pres_interpD u h.2).cocur
  | _, _, _, .lam t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact (proof_pres_interpD t h).cur
  | _, _, _, .app t v, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpD t h.1).comp (Pres.ev _)
  | _, _, _, .pair t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpD t h.1).pair (proof_pres_interpD u h.2)
  | _, _, _, .fst t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact (proof_pres_interpD t h).comp (Pres.pfst _ _ _)
  | _, _, _, .snd t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact (proof_pres_interpD t h).comp (Pres.psnd _ _ _)
  | _, _, _, .top, h => Pres.triv _
  | _, _, _, .inl t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact (proof_pres_interpD t h).comp (Pres.cinl _ _ _)
  | _, _, _, .inr t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact (proof_pres_interpD t h).comp (Pres.cinr _ _ _)
  | _, _, _, .match_ t u₁ u₂, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpD t h.1.1).comp ((proof_pres_interpD u₁ h.1.2).copair (proof_pres_interpD u₂ h.2))
  | _, _, _, .absurd t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact (proof_pres_interpD t h).comp (Pres.init _ _)
  | _, _, _, .opd f v, h => by simp [Cmp.isPure] at h
  | _, _, _, .opl f v t, h => by simp [Cmp.isPure] at h
  | _, _, _, .iter s t, h => by simp [Cmp.isPure] at h
  | _, _, _, .fix s t, h => by simp [Cmp.isPure] at h

theorem proof_pres_interpL : {Γ : Ctx S} → {Δ : Stoup S} → {Q : CTy S.Base} → (t : Cmp S Γ Δ Q) →
    t.isPure = true → Pres (N := M.toModel.dual) (I.codeL Q) (I.stpCodeL Δ) (I.interpC t)
  | _, _, _, .let_ v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact (proof_pres_interpL t h.2).reidx _
  | _, _, _, .letpair v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact ((proof_pres_interpL t h.2).reidx _).reidx _
  | _, _, _, .case v t₁ t₂, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.lift_case _ (proof_pres_interpL t₁ h.1.2) (proof_pres_interpL t₂ h.2)
  | _, _, _, .abort v, h => Pres.of_zero (I.interpV v) _
  | _, _, _, .stoup, h => by
    rw [interpC]
    exact Pres.id (N := M.toModel.dual) _ _
  | _, _, _, .lapp v t, h => by simp [Cmp.isPure] at h
  | _, _, _, .slet t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (proof_pres_interpL u h.2) (proof_pres_interpL t h.1)
  | _, _, _, .star, h => Pres.triv _
  | _, _, _, .letstar t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (proof_pres_interpL u h.2) (proof_pres_interpL t h.1)
  | _, _, _, .tens v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (Pres.ev _) (proof_pres_interpL t h.2)
  | _, _, _, .lettens t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (proof_pres_interpL u h.2).cur (proof_pres_interpL t h.1)
  | _, _, _, .lam t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact Pres.cocur (N := M.toModel.dual) (proof_pres_interpL t h)
  | _, _, _, .app t v, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (Pres.inn _) (proof_pres_interpL t h.1)
  | _, _, _, .pair t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.copair (N := M.toModel.dual) (proof_pres_interpL t h.1) (proof_pres_interpL u h.2)
  | _, _, _, .fst t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (Pres.cinl _ _ _) (proof_pres_interpL t h)
  | _, _, _, .snd t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (Pres.cinr _ _ _) (proof_pres_interpL t h)
  | _, _, _, .top, h => Pres.init (N := M.toModel.dual) _ _
  | _, _, _, .inl t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (Pres.pfst _ _ _) (proof_pres_interpL t h)
  | _, _, _, .inr t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (Pres.psnd _ _ _) (proof_pres_interpL t h)
  | _, _, _, .match_ t u₁ u₂, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual)
      (Pres.pair (N := M.toModel.dual) (proof_pres_interpL u₁ h.1.2) (proof_pres_interpL u₂ h.2))
      (proof_pres_interpL t h.1.1)
  | _, _, _, .absurd t, h => by
    simp only [Cmp.isPure] at h
    rw [interpC]
    exact Pres.comp (N := M.toModel.dual) (Pres.triv _) (proof_pres_interpL t h)
  | _, _, _, .opd f v, h => by simp [Cmp.isPure] at h
  | _, _, _, .opl f v t, h => by simp [Cmp.isPure] at h
  | _, _, _, .iter s t, h => by simp [Cmp.isPure] at h
  | _, _, _, .fix s t, h => by simp [Cmp.isPure] at h

end Interp

end EEC

end SSA
