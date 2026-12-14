module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
public import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
public import Silmaril.Semantics.Relational.LosslessBridge.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Unique

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain

open Silmaril.Relational

/-- One byte string determines the same ordered table across independent
witnesses. Only snapshot and frame parsing limits must agree. -/
theorem File.denote_eq {l r : Int32ByteArrayGroup.Limits} (a : File l) (b : File r)
    (snapshot : l.snapshot = r.snapshot) (framing : l.column.framing = r.column.framing)
    (bytes : a.bytes = b.bytes) : a.denote = b.denote :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.denote_eq a b snapshot framing bytes

/-- Lawfulness of the independent codec-0 mixed V2 PLAIN relation. -/
theorem valid_lawful (snapshot : Snapshot.Limits) (framing : Page.Limits) :
    FormatRelation.Lawful (valid snapshot framing) := by
  rintro bytes t u ⟨_, a, sa, fa, ba, rfl⟩ ⟨_, b, sb, fb, bb, rfl⟩
  exact a.denote_eq b (sa.trans sb.symm) (fa.trans fb.symm) (ba.trans bb.symm)

namespace File

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits)

/-- Every chunk has the name and physical type of its own schema position
and satisfies the strict interval bounds. -/
theorem associated {g : Footer.RowGroup} (mem : g ∈ file.metadata.rowGroups)
    (i : Fin file.schema.width) {c : Footer.ColumnChunk} (at_ : g.columns[i.val]? = some c) :
    c.metadata.pathInSchema = [(file.schema.kind i).1] ∧
      c.metadata.physicalType = (file.schema.kind i).2.physical ∧ Footer.ColumnBounds file.footer.start c :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.associated file mem i at_

/-- Derive the existing ordered file judgment at the original limits.
The snapshot and all page callbacks are proved from independent bytes. -/
theorem derivation : Nonempty (Ordered.Derivation limits file.bytes file.denote) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.derivation file

theorem valid : Ordered.valid file.bytes file.denote := ⟨limits, file.derivation⟩

/-- Strict snapshot and name binding recover each footer position. With the
remaining metadata limits and CRC policy for just that chunk, the actual
ordered reader returns its independently witnessed group column. -/
theorem read_columns :
    ∃ s, Snapshot.check (Failure := Unit) limits.snapshot file.bytes = .ok s ∧
      ∀ i : Fin file.schema.width, ∃ b : FlatColumn.Binding s (Ordered.selection (file.schema.kind i)),
        FlatColumn.bindColumn s (Ordered.selection (file.schema.kind i)) = .ok b ∧ b.columnOrdinal = i.val ∧
        ∀ j (hj : j < file.groups.length) g c, file.metadata.rowGroups[j]? = some g → g.columns[i.val]? = some c →
          Int32ByteArrayGroup.V2Plain.ChunkFits limits.column g c →
          (∀ frames, Page.HeaderWire.ChunkFrames limits.column.framing file.bytes
            (Int32ByteArrayGroup.V2Plain.dataSpan c.metadata) frames → ∀ f ∈ frames, f.value.crc = none) →
          Ordered.Bound.read limits j ⟨file.schema.kind i, b⟩ = .ok (file.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.read_columns file

/-- Transposition and group concatenation preserve every typed slot.
In particular nulls and present empty bytes remain distinct. -/
theorem project (i : Fin file.schema.width) :
    file.denote.rows.map (· i) = (file.groups.map fun g => g.values i).flatten :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.project file i

/-- The independent witness itself gives existence at its parsing limits. -/
theorem valid_denote : V2Plain.valid limits.snapshot limits.column.framing file.bytes file.denote :=
  ⟨limits, file, rfl, rfl, rfl, rfl⟩

theorem valid_iff (table : Scan.Observation String Value) :
    V2Plain.valid limits.snapshot limits.column.framing file.bytes table ↔ table = file.denote :=
  ⟨fun h => valid_lawful _ _ h file.valid_denote, fun eq => eq ▸ file.valid_denote⟩

end File

/-- Each independent mixed table also inhabits the earlier ordered relation. -/
theorem valid_ordered {snapshot : Snapshot.Limits} {framing : Page.Limits} {bytes : Bytes}
    {table : Scan.Observation String Value} (h : valid snapshot framing bytes table) :
    Ordered.valid bytes table := by
  obtain ⟨_, f, _, _, rfl, rfl⟩ := h
  exact f.valid

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
