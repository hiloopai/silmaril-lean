module

public import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Defs
import Silmaril.Formats.Sqlite.BTree.Wire.Local.Thms
import Silmaril.Formats.Sqlite.Integrity.Overflow.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Rooted.Image

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree
open Wire Wire.Tree Rooted

private theorem cell_iff {image : File.Image} {v : PageView} {slot : CellView × Nat}
    {e : CellEvidence} (size : 0 < (overflowGeometry image).content) :
    Image.cell? image v slot = some e ↔ Image.CellAt image v slot e := by
  unfold Image.cell? Image.CellAt
  cases slot.1.payload? with
  | none => simp [eq_comm]
  | some body =>
    simp only [bind, Option.bind_eq_some_iff, PayloadView.readOverflow?,
      Integrity.Overflow.readPayload?_eq_some_iff size]
    grind

private theorem replay_of_size {image : File.Image} {n : Nat} {p : PageEvidence}
    (size : 0 < (overflowGeometry image).content) :
    imageEvidence? image n = some p ↔ ImagePageAt image n p := by
  unfold imageEvidence? ImagePageAt
  simp only [Local.readImage?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    List.mapM_eq_some_iff_forall₂, cell_iff size]
  constructor
  · rintro ⟨localPage, ⟨bytes, located, read⟩, cells, aligned, children, links, rfl⟩
    refine ⟨bytes, localPage.view, cells, children, located, ?_, aligned, links, rfl⟩
    exact Local.projected_iff.mp (by rw [read]; rfl)
  · rintro ⟨bytes, v, cells, children, located, view, aligned, links, rfl⟩
    obtain ⟨localPage, read, rfl⟩ := Option.map_eq_some_iff.mp (Local.projected_iff.mpr view)
    exact ⟨localPage, ⟨bytes, located, read⟩, cells, aligned, children, links, rfl⟩

private theorem positive {image : File.Image} {n : Nat} {v : PageView}
    (layout : Local.Layout (.ofImage image) n v) : 0 < (overflowGeometry image).content := by
  have h : 480 ≤ image.header.usableSize := layout.1.1.usable
  change 0 < image.header.usableSize - 4
  omega

theorem replay {image : File.Image} {n : Nat} {p : PageEvidence} :
    imageEvidence? image n = some p ↔ ImagePageAt image n p := by
  constructor
  · intro h
    obtain ⟨page, _, _⟩ := Option.bind_eq_some_iff.mp h
    exact (replay_of_size (positive page.layout)).mp h
  · intro h
    obtain ⟨_, _, _, _, _, view, _⟩ := show ImagePageAt image n p from h
    exact (replay_of_size (positive view.layout)).mpr h

end Silmaril.Proofs.Formats.Sqlite.BTree.Rooted.Image
