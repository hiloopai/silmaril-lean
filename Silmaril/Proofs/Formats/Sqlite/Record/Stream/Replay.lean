module

public import Silmaril.Formats.Sqlite.Record.Stream.Defs
import Silmaril.Formats.Sqlite.Record.Layout.Thms
import Silmaril.Formats.Sqlite.File.View.Materialize.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Record.Stream

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Record

private theorem slice (view : File.View) :
    view.materialize.toList = (view.source.toList.drop view.start).take view.length := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < view.length
  · rw [File.View.materialize_get? _ _ h]
    simp [File.View.get?, h, Bytes.toList]
    rfl
  · simp [List.getElem?_eq_none (show view.materialize.toList.length ≤ i by
      simpa [File.View.materialize_length] using Nat.le_of_not_gt h), h]

private def width (c : Column) := (serialType c.code).width

private theorem bodies (src : Bytes) (cols : List Column) (start : Nat)
    (layout : ∀ slot column, cols[slot]? = some column →
      column.payload.source = src ∧
      column.payload.start = start + ((cols.take slot).map width).sum ∧
      column.payload.length = width column) :
    cols.flatMap (fun c => c.payload.materialize.toList) =
      (src.toList.drop start).take (cols.map width).sum := by
  induction cols generalizing start with
  | nil => simp
  | cons c cols ih =>
    obtain ⟨hs, ho, hw⟩ := layout 0 c rfl
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at ho
    have rest := ih (start + width c) (by
      intro slot column found
      simpa [Nat.add_assoc] using layout (slot + 1) column found)
    rw [List.flatMap_cons, rest, slice, hs, ho, hw]
    simp only [List.map_cons, List.sum_cons, List.take_add, List.drop_drop]

theorem replay {source : File.View} {record : Parsed}
    (read : parse? source = some record) :
    record.deparse = source.materialize.toList := by
  obtain ⟨src, size, layout⟩ := parse?_layout read
  unfold Parsed.deparse
  rw [src, bodies source.source _ (source.start + record.headerSize) layout, slice]
  change record.headerSize + (record.columns.toList.map width).sum = source.length at size
  rw [List.take_take, Nat.min_eq_left (by omega), ← size, List.take_add, List.drop_drop]

theorem prefix_iff {n : Nat} {input rest : List UInt8} {record : Parsed} :
    parsePrefix? n input = some (record, rest) ↔
      record.WellFormed ∧ record.source = File.View.ofBytes (Bytes.ofList record.deparse) ∧
      record.deparse.length = n ∧ record.deparse ++ rest = input := by
  constructor
  · unfold parsePrefix?
    split
    · rename_i fits
      intro read
      obtain ⟨r, parsed, pair⟩ := Option.map_eq_some_iff.mp read
      cases pair
      have src := (parse?_layout parsed).1
      have bytes := replay parsed
      simp [slice, File.View.ofBytes, Nat.min_eq_left fits, List.take_take] at bytes
      refine ⟨by simpa [Parsed.WellFormed, src] using parsed, ?_, ?_, ?_⟩
      · rw [bytes, src]
      · simp [bytes, Nat.min_eq_left fits]
      · simp [bytes]
    · simp
  · rintro ⟨ok, src, rfl, rfl⟩
    simp [parsePrefix?, ← src, show parse? record.source = some record from ok]

end Silmaril.Proofs.Formats.Sqlite.Record.Stream
