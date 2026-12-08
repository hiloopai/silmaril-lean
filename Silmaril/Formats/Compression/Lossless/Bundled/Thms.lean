module

public import Silmaril.Formats.Compression.Lossless.Bundled.Defs

/-! Basic laws of bundled codes: uniqueness of the denoted plaintext, the
order, and functoriality of pushforward. -/

public section

namespace Silmaril.Formats.Compression.Lossless

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- A stored form denotes at most one plaintext. -/
theorem eq_of_rel (L : Lossless α) {x y : α} {stored : Bytes} (hx : L.rel stored x)
    (hy : L.rel stored y) : x = y :=
  L.lawful hx hy

/-- The order on codes is inclusion of relations. -/
theorem le_iff {L M : Lossless α} : L ≤ M ↔ L.rel ≤ M.rel := Iff.rfl

/-- The empty code is least. -/
theorem bot_le (L : Lossless α) : (bot : Lossless α) ≤ L := fun _ _ h => h.elim

/-- A restriction lies below the code. -/
theorem inf_le (L : Lossless α) (R : Rel α) : L.inf R ≤ L := fun _ _ h => h.1

/-- A compatible join lies above both codes. -/
theorem le_sup_left (L M : Lossless α) (compatible : L.rel.Compatible M.rel) : L ≤ L.sup M compatible :=
  fun _ _ h => Or.inl h

/-- A compatible join lies above both codes. -/
theorem le_sup_right (L M : Lossless α) (compatible : L.rel.Compatible M.rel) : M ≤ L.sup M compatible :=
  fun _ _ h => Or.inr h

/-- Pushforward along the identity. -/
theorem push_id (L : Lossless α) : L.push id = L := Lossless.ext (Rel.push_id L.rel)

/-- Pushforward along a composite. -/
theorem push_comp (f : α → β) (g : β → γ) (L : Lossless α) : L.push (g ∘ f) = (L.push f).push g :=
  Lossless.ext (Rel.push_comp f g L.rel)

/-- Pushforward is monotone. -/
theorem push_mono (f : α → β) {L M : Lossless α} (le : L ≤ M) : L.push f ≤ M.push f :=
  Rel.push_mono f le

end Silmaril.Formats.Compression.Lossless
