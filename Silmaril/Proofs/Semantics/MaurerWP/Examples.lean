module

public import Silmaril.Semantics.MaurerWP.Examples.Defs
public import Silmaril.Semantics.MaurerWP.Footprint.Thms

public section

namespace Silmaril.Semantics.MaurerWP.Proofs

open Examples

theorem smallCounter_step (a : Op) (x : Nat) :
    smallCounter a x = if a = .inc ∧ x < 3 then some (x + 1) else none := by
  cases a <;> simp [smallCounter, finiteLeast, twice, trace, counter]
  have h : (x = 0 ∨ x = 1 ∨ x = 2) ↔ x < 3 := by omega
  simp [h]

theorem no_least_roundTrip :
    ¬ ∃ m, Satisfies m roundTrip ∧ ∀ n, Satisfies n roundTrip → Submodel m n := by
  rintro ⟨m, sat, lower⟩
  obtain ⟨t, r, _⟩ := sat ()
  obtain ⟨x, first, _⟩ := (run_cons_some m () [()] false t).mp r
  have h := lower stay (fun _ => ⟨false, rfl, rfl⟩) () false x first
  have k := lower flip (fun _ => ⟨false, rfl, rfl⟩) () false x first
  cases h.trans k.symm

end Silmaril.Semantics.MaurerWP.Proofs
