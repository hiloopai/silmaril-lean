module

public import Silmaril.Formats.Compression.Lossless.Reindex.Defs
public import Silmaril.Formats.Compression.Lossless.Rel.Thms
public import Mathlib.Order.GaloisConnection.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Reindex

open Silmaril.Formats.Compression.Lossless

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

theorem push_lawful (f : α → β) {R : Rel α} (lawful : R.Lawful) : (Rel.push f R).Lawful := by
  rintro _ _ stored ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
  rw [lawful hx hx']

theorem push_mono (f : α → β) {R S : Rel α} (le : R ≤ S) : Rel.push f R ≤ Rel.push f S := by
  rintro stored _ ⟨x, hx, rfl⟩
  exact ⟨x, le _ _ hx, rfl⟩

theorem push_id (R : Rel α) : Rel.push id R = R := by
  funext stored x
  apply propext
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hx; exact ⟨x, hx, rfl⟩

theorem push_comp (f : α → β) (g : β → γ) (R : Rel α) :
    Rel.push (g ∘ f) R = Rel.push g (Rel.push f R) := by
  funext stored z
  apply propext
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩

theorem push_le_iff (f : α → β) (R : Rel α) (S : Rel β) : Rel.push f R ≤ S ↔ Rel.Preserves f R S := by
  constructor
  · intro le stored x hx; exact le _ _ ⟨x, hx, rfl⟩
  · rintro preserves stored _ ⟨x, hx, rfl⟩; exact preserves stored x hx

theorem gc_push_pull (f : α → β) : GaloisConnection (Rel.push f) (Rel.pull f) := by
  intro R S
  rw [push_le_iff]
  rfl

theorem pull_lawful {f : α → β} (injective : Function.Injective f) {S : Rel β} (lawful : S.Lawful) :
    (Rel.pull f S).Lawful :=
  fun h h' => injective (lawful h h')

theorem pull_not_lawful :
    ∃ (f : Bool → Unit) (S : Rel Unit), S.Lawful ∧ ¬ (Rel.pull f S).Lawful := by
  refine ⟨fun _ => (), fun _ _ => True, fun {x y} _ _ _ => Subsingleton.elim x y, ?_⟩
  intro lawful
  have := lawful (x := true) (y := false) (stored := []) trivial trivial
  simp at this

end Silmaril.Proofs.Formats.Compression.Lossless.Reindex
