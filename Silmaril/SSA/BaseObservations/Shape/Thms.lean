module

public import Silmaril.SSA.BaseObservations.Shape.Defs
import Silmaril.Proofs.SSA.BaseObservations.Shape

/-! Silmaril proofs for Neel Krishnaswami's λ_lab with assertions.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseObservations.Shape

open Ref Conservativity.Sequential

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Δ Γ : Ctx S} {l : S.LTy} {p : S.CTy}

/-- Erasure factors through the retained variables, including under recursive labels. -/
theorem erase_into (r : RTm I Γ l p) (ρ : Ren Δ Γ) (h : Uses r ρ) :
    ∃ u : LTm S Δ l p, erase r = some (u.ren ρ) :=
  Proofs.erase_into r ρ h

/-- S1 for regions and label terms. The indices give the erased type
without assuming any particular refinement, mode or effect. -/
theorem erase_exists (r : RTm I Γ l p) (h : Uses r (Ren.id Γ)) :
    ∃ u : LTm S Γ l p, erase r = some u := by
  obtain ⟨u, e⟩ := erase_into r (Ren.id Γ) h
  exact ⟨_, e⟩

end SSA.BaseObservations.Shape
