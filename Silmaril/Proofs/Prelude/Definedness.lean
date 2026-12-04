module

public import Silmaril.Prelude.Definedness.Defs
import Mathlib.Order.Basic

/-! Proofs for `Silmaril.Prelude.Definedness.Thms`: global order notions against their relative
counterparts, under uniqueness or preorder equivalence of the undefined values. -/

public section

namespace Silmaril.Proofs.Prelude.Definedness

open Silmaril

universe u

variable {α : Type u} [HasDefinedness α]

theorem isBot_iff_belowDefined [Preorder α] (hE : UndefinedEquivalent α) {u : α}
    (hu : IsUndefined u) : IsBot u ↔ BelowDefined u := by
  refine ⟨fun h a _ => h a, fun h a => ?_⟩
  by_cases ha : IsDefined a
  · exact h a ha
  · exact hE u a hu ha

theorem isTop_iff_aboveDefined [Preorder α] (hE : UndefinedEquivalent α) {u : α}
    (hu : IsUndefined u) : IsTop u ↔ AboveDefined u := by
  refine ⟨fun h a _ => h a, fun h a => ?_⟩
  by_cases ha : IsDefined a
  · exact h a ha
  · exact hE a u ha hu

theorem incomparableDefined_of_isIsolated [LE α] {u : α} (hu : IsUndefined u)
    (h : IsIsolated u) : IncomparableDefined u := by
  intro a ha
  refine h a ?_
  rintro rfl
  exact hu ha

theorem isIsolated_iff_incomparableDefined [LE α] (hU : UniqueUndefined α) {u : α}
    (hu : IsUndefined u) : IsIsolated u ↔ IncomparableDefined u := by
  refine ⟨incomparableDefined_of_isIsolated hu, fun h a hne => ?_⟩
  by_cases ha : IsDefined a
  · exact h a ha
  · exact absurd (hU a u ha hu) hne

theorem uniqueUndefined_of_isIsolated [LE α] (hE : UndefinedEquivalent α) {u : α}
    (hu : IsUndefined u) (h : IsIsolated u) : UniqueUndefined α := by
  have key : ∀ a : α, IsUndefined a → a = u := fun a ha => by
    by_contra hne
    exact (h a hne).1 (hE u a hu ha)
  intro a b ha hb
  rw [key a ha, key b hb]

theorem subsingleton_iff [HasUndef α] :
    Subsingleton α ↔ NoneDefined α ∧ UniqueUndefined α := by
  constructor
  · intro _
    refine ⟨fun a ha => undef_not_defined (Subsingleton.elim a (undef : α) ▸ ha), ?_⟩
    exact fun a b _ _ => Subsingleton.elim a b
  · rintro ⟨hN, hU⟩
    exact ⟨fun a b => hU a b (hN a) (hN b)⟩

end Silmaril.Proofs.Prelude.Definedness
