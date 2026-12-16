module

public import Silmaril.Formats.Sqlite.TableLeaf.Blob.Defs
public import Silmaril.Formats.Sqlite.Record.Row.Thms
import Silmaril.Formats.Sqlite.Varint.Thms
import Silmaril.Formats.Sqlite.File.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.TableLeaf

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.TableLeaf

theorem row?_iff (c : Cell) (row : Int × List Value) :
    row? c = some row ↔ ∃ amount : Int64,
      Sources.Reads (Record.Row.values? .utf8) c.payloadView [.null, .integer amount] ∧
      row = (c.key.toInt, [.integer c.key, .integer amount]) := by
  simp only [Sources.reads_iff, Record.Row.values?, Record.Row.decoded?, row?, bind]
  change ((Record.decode? .utf8 c.payload).bind _) = _ ↔
    ∃ a, ((Record.decode? .utf8 c.payload).map Array.toList) = some [.null, .integer a] ∧ _
  cases Record.decode? .utf8 c.payload with
  | none => simp
  | some fs =>
    simp only [Option.bind_some, Option.map_some, Option.some.injEq]
    split <;> grind

theorem cell?_payload {page : File.View} {start : Nat} {c : Cell}
    (h : cell? page start = some c) :
    ∃ pos, c.start = start ∧ start < pos ∧ c.stop = max (pos + c.payload.length) (start + 4) ∧
      c.stop ≤ page.length ∧ c.payload.length ≤ 477 ∧
      Blob.ReadBoth (Blob.segment ⟨pos, c.payload.length⟩) page c.payloadView := by
  simp [cell?, guard, bind, Option.bind_eq_some_iff] at h
  obtain ⟨size, first, lenRead, small, key, pos, keyRead, v, sliced, fits, rfl⟩ := h
  obtain ⟨src, off, len, bound⟩ := File.View.sub?_spec page v pos size sliced
  have before := (Varint.readAux?_progress _ _ _ _ _ _ lenRead).1
  have after := (Varint.read?_progress _ _ _ _ keyRead).1
  simp only [File.View.materialize_length, len]
  refine ⟨pos, True.intro, Nat.lt_trans before after, rfl, max_le fits.1 fits.2, small, ?_⟩
  rw [Blob.readBoth_segment_iff]
  change Blob.segment? _ page.materialize.data = some v.materialize.data
  have hit : (Span.mk pos size).Fits page.materialize.data.size := by
    change pos + size ≤ page.materialize.length
    rwa [File.View.materialize_length]
  rw [Blob.segment?, ite_eq_left hit]
  simp only [File.View.materialize, Span.stop, ByteArray.extract_extract, src, off, len]
  rw [Nat.min_eq_left (Nat.add_le_add_left bound page.start), Nat.add_assoc]

end Silmaril.Proofs.Formats.Sqlite.TableLeaf
