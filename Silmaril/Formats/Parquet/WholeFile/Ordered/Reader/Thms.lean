module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Reader

/-! Soundness of the ordered flat PLAIN reader. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered

open Silmaril.Relational
open Silmaril.Formats.Parquet

/-- A successful dependent sequence returns each component's result. -/
theorem sequenceFin_ok {ε : Type} {n : Nat} {β : Fin n → Type}
    {f : (i : Fin n) → Except ε (β i)} {g : (i : Fin n) → β i}
    (read : sequenceFin f = .ok g) (i : Fin n) : f i = .ok (g i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.sequenceFin_ok read i

/-- A successful open is bound to the snapshot of exactly the source bytes. -/
theorem openFile_snapshot {limits : Int32ByteArrayGroup.Limits} {source : Silmaril.Formats.Bytes}
    {checked : Checked} (opened : openFile limits source = .ok checked) :
    Snapshot.check (Failure := Unit) limits.snapshot source = .ok checked.snapshot :=
  Proofs.Formats.Parquet.WholeFile.Ordered.openFile_snapshot opened

/-- Every leaf of a read group carries its own source-bound chunk evidence in the
same footer group, aligned to the footer row count. -/
theorem readGroup_wire {checked : Checked} {limits : Int32ByteArrayGroup.Limits} {index : Nat}
    {columns : Scan.Columns checked.schema Value}
    (read : checked.readGroup limits index = .ok columns) :
    ∃ group, checked.snapshot.groupAt index = some group ∧
      columns.rowCount = group.numRows.toNat ∧
      ∀ i, ColumnWire limits index group (checked.schema.kind i) (checked.binding i)
        (columns.values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.readGroup_wire read

/-- Soundness: a successful read is admitted by the ordered relation. -/
theorem readFile_valid {limits : Int32ByteArrayGroup.Limits} {source : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (read : readFile limits source = .ok table) :
    valid source table :=
  Proofs.Formats.Parquet.WholeFile.Ordered.readFile_valid read

end Silmaril.Formats.Parquet.WholeFile.Ordered
