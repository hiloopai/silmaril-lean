module

public import Silmaril.Logic.Lem.Indreln.Positive.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Proofs

open Core
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  (M : Model F) (δ : TyEnv n) (rs : List (Clause F σ))

theorem prefixed_iff (X : Relations T σ δ) : consequences M δ rs X ≤ X ↔ Closed M δ rs X := by
  constructor
  · intro p r hr ρ on
    exact p _ ⟨r, hr, ρ, on, rfl⟩
  · rintro closed i xs ⟨r, hr, ρ, on, eq⟩
    have h := closed r hr ρ on
    rw [eq] at h
    exact h

theorem monotone_of
    (on : ∀ r ∈ rs, ∀ ρ, Monotone (fun X => r.enabled M δ X ρ))
    (same : ∀ r ∈ rs, ∀ ρ X Y, X ≤ Y → r.enabled M δ X ρ → r.result M δ X ρ = r.result M δ Y ρ) :
    Monotone (consequences M δ rs) := by
  rintro X Y le i xs ⟨r, hr, ρ, h, e⟩
  exact ⟨r, hr, ρ, on r hr ρ le h, (same r hr ρ X Y le h).symm.trans e⟩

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
