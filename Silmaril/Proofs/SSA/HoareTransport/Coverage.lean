module

public import Silmaril.SSA.HoareTransport.Defs

public section

namespace Silmaril.SSA.HoareTransport.Proofs

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed Logic.Hoare.Transport

universe u

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A X]
  {C D : Type*} {O : Observations A W X C} {N : Observations A W X D}
  {c : C} {P : Set W} {Q : Set (X × W)}

theorem total_iff : Plain.TotalCorrectness (logic O) P c Q ↔
    ∀ h ∈ P, ∀ g w, Join h g w → (O c w).Nonempty ∧ O c w ⊆ framed Q g := by
  constructor
  · rintro ⟨hs, ht⟩ h hp g w hj
    obtain ⟨hn, hb, hd⟩ := ht h hp g w hj
    refine ⟨hn, fun a ha => ?_⟩
    rcases hs h hp g w hj ha with rfl | rfl | ok
    · exact (hb ha).elim
    · exact (hd ha).elim
    · exact ok
  · intro ht
    refine ⟨fun h hp g w hj _ ha => Or.inr (Or.inr ((ht h hp g w hj).2 ha)), ?_⟩
    intro h hp g w hj
    obtain ⟨hn, hs⟩ := ht h hp g w hj
    refine ⟨hn, ?_, ?_⟩ <;> intro bad
    all_goals obtain ⟨_, _, _, _, impossible, _⟩ := hs bad; cases impossible

theorem total_of_coverage (compile : C → D)
    (cover : ∀ c w, N (compile c) w ⊆ O c w)
    (progress : ∀ c w, (∃ r, .exit r ∈ O c w) → (N (compile c) w).Nonempty)
    (ht : Plain.TotalCorrectness (logic O) P c Q) :
    Plain.TotalCorrectness (logic N) P (compile c) Q := by
  refine total_iff.mpr fun h hp g w hj => ?_
  obtain ⟨⟨a, ha⟩, hall⟩ := total_iff.mp ht h hp g w hj
  obtain ⟨B, x, k, v, rfl, _⟩ := hall ha
  exact ⟨progress c w ⟨_, ha⟩, (cover c w).trans hall⟩

end Silmaril.SSA.HoareTransport.Proofs
