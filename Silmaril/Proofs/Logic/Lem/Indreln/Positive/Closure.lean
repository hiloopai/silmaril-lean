module

public import Silmaril.Logic.Lem.Indreln.Positive.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Proofs

open Core
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  {I : Telescope n} (M : Model F) (δ : TyEnv n) (ds : Env δ I.types) (rs : List (Clause F σ I))

theorem prefixedAt_iff (X : Relations T σ δ) : consequencesAt M δ ds rs X ≤ X ↔ ClosedAt M δ ds rs X := by
  constructor
  · intro p r hr ρ on
    exact p _ ⟨r, hr, ρ, on, rfl⟩
  · rintro closed i xs ⟨r, hr, ρ, on, eq⟩
    have h := closed r hr ρ on
    rw [eq] at h
    exact h

theorem monotoneAt_of
    (on : ∀ r ∈ rs, ∀ ρ, Monotone (fun X => r.enabledAt M δ ds X ρ))
    (same : ∀ r ∈ rs, ∀ ρ X Y, X ≤ Y → r.enabledAt M δ ds X ρ → r.resultAt M δ ds X ρ = r.resultAt M δ ds Y ρ) :
    Monotone (consequencesAt M δ ds rs) := by
  rintro X Y le i xs ⟨r, hr, ρ, h, e⟩
  exact ⟨r, hr, ρ, on r hr ρ le h, (same r hr ρ X Y le h).symm.trans e⟩

variable (rs : List (Clause F σ))

theorem eq_model (h : ∀ δ, Monotone (consequences M δ rs)) (N : Model (declarations σ))
    (agree : ∀ δ, relations (fun i => N _ (.rel i) δ) = denotes M δ rs (h δ)) :
    N = model M rs h := by
  funext s c
  cases c with
  | rel i =>
    funext δ
    apply applyPred_ext
    intro xs
    change xs ∈ relations (fun j => N _ (.rel j) δ) i ↔ xs ∈ relations (characteristic _) i
    rw [relations_characteristic, agree]

end Silmaril.Logic.Lem.Indreln.Positive.Proofs
