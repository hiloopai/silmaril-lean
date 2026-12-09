module

public import Silmaril.Formats.Sqlite.File.PagePatch.Defs
import Silmaril.Proofs.Formats.Sqlite.File.PagePatch.Effect

public section
namespace Silmaril.Formats.Sqlite.File.PagePatch

/-- Exact acceptance criterion for the physical primitive. -/
theorem apply?_isSome_iff (patch : PagePatch) (image : Image) :
    (patch.apply? image).isSome ↔
      0 < patch.expected.length ∧ patch.expected.length = patch.replacement.length ∧
        (patch.span? image).map View.materialize = some patch.expected := by
  unfold apply?
  cases patch.span? image <;> simp

/-- Success validates the old bytes and preserves length and every byte
outside the specified span, even on images with reserved or trailing bytes. -/
theorem apply?_effect {patch : PagePatch} {image : Image} {out : Bytes}
    (h : patch.apply? image = some out) : patch.Effect image out :=
  Silmaril.Proofs.Formats.Sqlite.File.PagePatch.apply?_effect h

end Silmaril.Formats.Sqlite.File.PagePatch
