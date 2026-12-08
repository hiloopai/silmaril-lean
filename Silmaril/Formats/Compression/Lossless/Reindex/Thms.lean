module

public import Silmaril.Formats.Compression.Lossless.Reindex.Defs
public import Silmaril.Formats.Compression.Lossless.Rel.Thms
public import Mathlib.Order.GaloisConnection.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Reindex

/-! Pushforward preserves lawfulness, is monotone and functorial, and
`push f R ≤ S` exactly when `f` preserves the encoding. `push f ⊣ pull f` on
all relations. Pullback preserves lawfulness along injective maps only; along a
non-injective map it can fail, so no reindexing adjunction is claimed on
lawful relations. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Rel

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Pushforward along any map preserves lawfulness. -/
theorem push_lawful (f : α → β) {R : Rel α} (lawful : R.Lawful) : (push f R).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Reindex.push_lawful; assumption

/-- Pushforward is monotone. -/
theorem push_mono (f : α → β) {R S : Rel α} (le : R ≤ S) : push f R ≤ push f S := by
  apply Proofs.Formats.Compression.Lossless.Reindex.push_mono; assumption

/-- Pushforward along the identity. -/
theorem push_id (R : Rel α) : push id R = R := by
  apply Proofs.Formats.Compression.Lossless.Reindex.push_id

/-- Pushforward along a composite. -/
theorem push_comp (f : α → β) (g : β → γ) (R : Rel α) : push (g ∘ f) R = push g (push f R) := by
  apply Proofs.Formats.Compression.Lossless.Reindex.push_comp

/-- `push f R ≤ S` exactly when `f` preserves the encoding. -/
theorem push_le_iff (f : α → β) (R : Rel α) (S : Rel β) : push f R ≤ S ↔ Preserves f R S := by
  apply Proofs.Formats.Compression.Lossless.Reindex.push_le_iff

/-- Pushforward is left adjoint to pullback, on all relations. -/
theorem gc_push_pull (f : α → β) : GaloisConnection (push f) (pull f) := by
  apply Proofs.Formats.Compression.Lossless.Reindex.gc_push_pull

/-- Pullback along an injective map preserves lawfulness. -/
theorem pull_lawful {f : α → β} (injective : Function.Injective f) {S : Rel β} (lawful : S.Lawful) :
    (pull f S).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Reindex.pull_lawful <;> assumption

/-- Pullback along a non-injective map can lose lawfulness. -/
theorem pull_not_lawful : ∃ (f : Bool → Unit) (S : Rel Unit), S.Lawful ∧ ¬ (pull f S).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Reindex.pull_not_lawful

end Silmaril.Formats.Compression.Lossless.Rel
