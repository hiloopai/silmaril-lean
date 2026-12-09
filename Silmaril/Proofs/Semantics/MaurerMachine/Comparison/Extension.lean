module

public import Silmaril.Semantics.MaurerMachine.Comparison.Defs

public section

namespace Silmaril.Proofs.Semantics.MaurerMachine

open Silmaril.Semantics.MaurerMachine

universe u
variable (C : Computer.{u})

theorem exists_named_extension_iff :
    (∃ H : Machine, H.computer = C ∧ Nonempty H.A) ↔
      Nonempty C.Op ∧ Nonempty C.BooleanCell := by
  constructor
  · rintro ⟨H, rfl, ⟨a⟩⟩
    exact ⟨⟨H.op a⟩, ⟨H.booleanCell a⟩⟩
  · rintro ⟨ho, ⟨r⟩⟩
    exact ⟨C.nameAll r, rfl, ho⟩

theorem exists_covering_extension_iff :
    (∃ H : Machine, H.computer = C ∧ Function.Surjective H.op) ↔
      Nonempty C.M ∧ (Nonempty C.Op → Nonempty C.BooleanCell) := by
  constructor
  · rintro ⟨H, rfl, hs⟩
    refine ⟨H.memory_nonempty, ?_⟩
    rintro ⟨o⟩
    obtain ⟨a, _⟩ := hs o
    exact ⟨H.booleanCell a⟩
  · rintro ⟨hm, hr⟩
    by_cases h : Nonempty C.Op
    · obtain ⟨r⟩ := hr h
      exact ⟨C.nameAll r, rfl, fun o => ⟨o, rfl⟩⟩
    · exact ⟨C.silent hm, rfl, fun o => (h ⟨o⟩).elim⟩

end Silmaril.Proofs.Semantics.MaurerMachine
