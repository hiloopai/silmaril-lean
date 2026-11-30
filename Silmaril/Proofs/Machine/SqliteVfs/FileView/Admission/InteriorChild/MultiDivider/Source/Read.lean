module

public import Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider.Defs

@[expose] public section

namespace Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider.Source

open Silmaril.Formats.Sqlite
open Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider

private def readCell (view : File.View) (base content index : Nat) : Option Divider := do
  let start ← view.be? (base + 12 + 2 * index) 2
  guard (content ≤ start && start + 4 < view.length)
  let child ← view.be? start 4
  let (key, stop) ← Varint.read? view (start + 4)
  pure ⟨child, File.signed 8 key.toNat, start, stop⟩

private theorem indexed_mapM {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (mapped : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ (index : Nat) value, ys[index]? = some value →
      xs[index]?.bind f = some value := by
  induction xs generalizing ys with
  | nil =>
    cases mapped
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨y, head, mapped⟩ := Option.bind_eq_some_iff.mp mapped
    obtain ⟨tail, tailMapped, result⟩ := Option.bind_eq_some_iff.mp mapped
    cases result
    obtain ⟨length, matching⟩ := ih tail tailMapped
    refine ⟨by simp [length], ?_⟩
    intro index value found
    cases index with
    | zero => simpa [List.getElem?_cons_zero, head] using found
    | succ index => exact matching index value found

private theorem cell_source (view : File.View) (base content index : Nat) (cell : Divider)
    (parsed : readCell view base content index = some cell) :
    view.be? (base + 12 + 2 * index) 2 = some cell.start ∧
      view.be? cell.start 4 = some cell.leftChild ∧
      ∃ bits : UInt64, Varint.read? view (cell.start + 4) = some (bits, cell.stop) ∧
        cell.upperKey = File.signed 8 bits.toNat := by
  unfold readCell at parsed
  obtain ⟨start, pointer, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨child, childBytes, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨key, stop⟩, keyBytes, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  cases parsed
  exact ⟨pointer, childBytes, key, keyBytes, rfl⟩

/-- The parser preserves pointer-array order including each cell offset,
child pointer and exact signed varint decode. The special rightmost
pointer is read from the table-interior header. -/
theorem decoded_pointer_sources (view : File.View) (base : Nat) (page : Interior)
    (parsed : Interior.read? view base = some page) :
    view.be? (base + 3) 2 = some page.dividers.length ∧
      view.be? (base + 8) 4 = some page.rightmost ∧
      ∀ index cell, page.dividers[index]? = some cell →
        view.be? (base + 12 + 2 * index) 2 = some cell.start ∧
        view.be? cell.start 4 = some cell.leftChild ∧
        ∃ bits : UInt64, Varint.read? view (cell.start + 4) = some (bits, cell.stop) ∧
          cell.upperKey = File.signed 8 bits.toNat := by
  have packed : Interior.read?.readPacked? view base = some page := by
    unfold Interior.read? at parsed
    split at parsed
    · contradiction
    · rename_i interior raw
      split at parsed
      · cases parsed
        exact raw
      · contradiction
  unfold Interior.read?.readPacked? at packed
  obtain ⟨_, _, packed⟩ := Option.bind_eq_some_iff.mp packed
  obtain ⟨_, _, packed⟩ := Option.bind_eq_some_iff.mp packed
  obtain ⟨count, countBytes, packed⟩ := Option.bind_eq_some_iff.mp packed
  obtain ⟨content, _, packed⟩ := Option.bind_eq_some_iff.mp packed
  obtain ⟨_, _, packed⟩ := Option.bind_eq_some_iff.mp packed
  obtain ⟨rightmost, rightmostBytes, packed⟩ := Option.bind_eq_some_iff.mp packed
  obtain ⟨cells, decodedCells, packed⟩ := Option.bind_eq_some_iff.mp packed
  obtain ⟨_, _, packed⟩ := Option.bind_eq_some_iff.mp packed
  cases packed
  have mapped : (List.range count).mapM (readCell view base content) = some cells := decodedCells
  obtain ⟨length, atIndex⟩ := indexed_mapM (readCell view base content) (List.range count) cells mapped
  simp only [List.length_range] at length
  refine ⟨by simpa [length] using countBytes, rightmostBytes, ?_⟩
  intro index cell located
  have within := (List.getElem_of_getElem? located).1
  rw [length] at within
  have entry := atIndex index cell located
  rw [List.getElem?_range within] at entry
  exact cell_source view base content index cell entry

end Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider.Source
