module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # Proofs: equal seed keys, equal satisfiability under every suffix

Proofs of `Conditions.Thms.satisfiable_append_of_seedKey`. `satisfiable` of `s ++ l` is,
configuration by configuration, `s`'s entry of the key and `l`'s literals; equal keys give
equal entries on every retained configuration, so seeds with equal keys tested under the
same appended literals yield the same result. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.PlanKey

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

theorem satisfiable_append_of_seedKey {vs : Vars} {configs : List Config} {s₁ s₂ : Literals}
    (h : seedKey vs configs s₁ = seedKey vs configs s₂) (l : Literals) :
    satisfiable vs configs (s₁ ++ l) = satisfiable vs configs (s₂ ++ l) := by
  have hpt : ∀ ρ ∈ configs, (s₁.all fun (c, b) => eval vs ρ c == b) =
      (s₂.all fun (c, b) => eval vs ρ c == b) :=
    List.map_inj_left.mp h
  simp only [satisfiable, List.all_append]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨ρ, hρ, h1, h2⟩; exact ⟨ρ, hρ, (hpt ρ hρ) ▸ h1, h2⟩
  · rintro ⟨ρ, hρ, h1, h2⟩; exact ⟨ρ, hρ, (hpt ρ hρ).symm ▸ h1, h2⟩

theorem seedKey_append_of_seedKey {vs : Vars} {configs : List Config} {s₁ s₂ : Literals}
    (h : seedKey vs configs s₁ = seedKey vs configs s₂) (l : Literals) :
    seedKey vs configs (s₁ ++ l) = seedKey vs configs (s₂ ++ l) := by
  have hpt : ∀ ρ ∈ configs, (s₁.all fun (c, b) => eval vs ρ c == b) =
      (s₂.all fun (c, b) => eval vs ρ c == b) :=
    List.map_inj_left.mp h
  simp only [seedKey, List.all_append]
  exact List.map_inj_left.mpr fun ρ hρ => by rw [hpt ρ hρ]

/-! ## An example -/

theorem exSeeds_ne : exSeed₁ ≠ exSeed₂ := by
  simp [exSeed₁, exSeed₂]

theorem exSeeds_key : seedKey exVars exConfigs exSeed₁ = seedKey exVars exConfigs exSeed₂ := by
  decide

theorem exSuffix_cuts :
    seedKey exVars exConfigs exSeed₁ = [true, true, false, false] ∧
      seedKey exVars exConfigs (exSeed₁ ++ exSuffix) = [true, false, false, false] := by
  decide

theorem exSuffix_unsat :
    satisfiable exVars exConfigs (exSeed₁ ++ exSuffixFalse) = false ∧
      satisfiable exVars exConfigs (exSeed₂ ++ exSuffixFalse) = false := by
  decide

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.PlanKey
