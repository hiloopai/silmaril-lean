module

public import Silmaril.Formats.Sqlite.File.Freelist.Trunk.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Freelist.Trunk.Wire

public section
namespace Silmaril.Formats.Sqlite.File

theorem parseFreelistTrunk?_iff (image : Image) (number : Nat) (t : FreelistTrunk)
    (room : 8 ≤ image.header.usableSize) :
    parseFreelistTrunk? image number = some t ↔ FreelistTrunk.At image number t :=
  Silmaril.Proofs.Formats.Sqlite.File.Freelist.Trunk.parseFreelistTrunk?_iff image number t room

namespace FreelistTrunk

/-- Forgetting the usable-size index gives exactly the general predicate
intersected with capacity. Use `header.usableSize` for a storage page. -/
theorem sized_projection (P : FreelistTrunk → Prop) (usable : Nat) (t : FreelistTrunk) :
    (∃ x : Sized usable, P x.val ∧ x.val = t) ↔ P t ∧ Fits usable t := by
  constructor
  · rintro ⟨x, h, rfl⟩; exact ⟨h, x.property⟩
  · rintro ⟨h, hf⟩; exact ⟨⟨t, hf⟩, h, rfl⟩

theorem LegacyUnused.fits {usable : Nat} {t : FreelistTrunk} (h : LegacyUnused usable t) :
    Fits usable t := by
  unfold Fits LegacyUnused at *
  omega

theorem Fits.active_end {usable : Nat} {t : FreelistTrunk} (h : Fits usable t) :
    8 + 4*t.leaves.size ≤ usable := by
  unfold Fits at h
  omega

end FreelistTrunk
end Silmaril.Formats.Sqlite.File
