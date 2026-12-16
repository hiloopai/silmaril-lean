module

public import Silmaril.Formats.Sqlite.TableLeaf.Blob.Defs
public import Silmaril.Formats.Sqlite.Record.Row.Thms
import Silmaril.Proofs.Formats.Sqlite.TableLeaf.Blob.Reads

/-! The local payload, its checked record and the INTEGER PRIMARY KEY projection. -/

public section
namespace Silmaril.Formats.Sqlite.TableLeaf

@[simp] theorem Cell.payload_length (c : Cell) : Blob.byteLength c.payloadView = c.payload.length := rfl

theorem Cell.payload_valEq (c : Cell) : Blob.ValEq c.payloadView c.payload :=
  (Blob.valEq_iff_bytes_eq _ _).2 rfl

theorem Cell.record?_iff (c : Cell) (s : Record.Wire.RecordSnapshot) :
    c.record? = some s ↔ Blob.ValEq c.payloadView s :=
  Snapshot.readFrom?_iff _ _

/-- The payload starts after framing. A short cell may have padding after the payload. -/
theorem cell?_payload {page : File.View} {start : Nat} {c : Cell}
    (h : cell? page start = some c) :
    ∃ pos, c.start = start ∧ start < pos ∧ c.stop = max (pos + c.payload.length) (start + 4) ∧
      c.stop ≤ page.length ∧ c.payload.length ≤ 477 ∧
      Blob.ReadBoth (Blob.segment ⟨pos, c.payload.length⟩) page c.payloadView :=
  Proofs.Formats.Sqlite.TableLeaf.cell?_payload h

/-- In the two-column sample schema, the stored NULL takes the cell's signed rowid. -/
theorem row?_iff (c : Cell) (row : Int × List Value) :
    row? c = some row ↔ ∃ amount : Int64,
      Sources.Reads (Record.Row.values? .utf8) c.payloadView [.null, .integer amount] ∧
      row = (c.key.toInt, [.integer c.key, .integer amount]) :=
  Proofs.Formats.Sqlite.TableLeaf.row?_iff c row

end Silmaril.Formats.Sqlite.TableLeaf
