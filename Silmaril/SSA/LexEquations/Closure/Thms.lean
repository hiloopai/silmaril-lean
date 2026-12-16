module

public import Silmaril.SSA.LexEquations.Region.Thms
import Silmaril.Proofs.SSA.LexEquations.Closure

/-! # Closure of paper region equations under value substitution -/

public section

namespace SSA.LexEquations

open Rgn

variable {S : Sig} {Γ Δ Θ K L N M : Ctx S} {A B C : S.Ty}

/-- The identity value substitution leaves regions unchanged. -/
theorem region_subst_id (r : Rgn S Γ L) : r.subst (Subst.id Γ) = r :=
  Proofs.rsubst_id r

/-- Value substitutions compose through every where-block. -/
theorem region_subst_comp (r : Rgn S Γ L) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (r.subst σ).subst τ = r.subst (σ.comp τ) :=
  Proofs.rsubst_comp r σ τ

/-- Substituting renamed variables performs renaming. -/
theorem region_subst_ofRen (r : Rgn S Γ L) (ρ : Ren Γ Δ) : r.subst (Subst.ofRen ρ) = r.ren ρ :=
  Proofs.rsubst_ofRen r ρ

/-- A pure term of empty type equates all paper regions. -/
theorem RegionEq.initial_of_pure (v : Tm S .pure Γ .zero) {r s : Rgn S Γ L}
    (hr : IsPaper r) (hs : IsPaper s) : RegionEq r s :=
  Proofs.region_initial_of_pure v hr hs

/-- Substitute into a derivation in Figures 17–20, including uniformity. -/
theorem RegionEq.subst {r s : Rgn S Γ L} (h : RegionEq r s) (σ : Subst Γ Δ) :
    RegionEq (r.subst σ) (s.subst σ) :=
  Proofs.region_subst h σ

/-- Renaming preserves the unextended derivation. -/
theorem RegionEq.ren {r s : Rgn S Γ L} (h : RegionEq r s) (ρ : Ren Γ Δ) :
    RegionEq (r.ren ρ) (s.ren ρ) := by
  simpa only [region_subst_ofRen] using h.subst (Subst.ofRen ρ)

end SSA.LexEquations
