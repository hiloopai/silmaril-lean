module

public import Silmaril.Formats.Sqlite.Record.Stream.Defs
public import Silmaril.Formats.Sqlite.Record.Admission.Thms
public import Silmaril.Formats.Sqlite.Record.Raw.Projection.Thms
import Silmaril.Proofs.Formats.Sqlite.Record.Stream.Replay

public section
namespace Silmaril.Formats.Sqlite.Record

/-- Byte equality for every admitted view, including subviews of larger files. -/
theorem deparse_of_parse {source : File.View} {record : Parsed}
    (read : parse? source = some record) :
    record.deparse = source.materialize.toList :=
  Silmaril.Proofs.Formats.Sqlite.Record.Stream.replay read

/-- Both directions of the stream contract. Equality of parsed objects
includes their backing source, hence the explicit whole-frame view. -/
theorem parsePrefix?_iff {n : Nat} {input rest : List UInt8} {record : Parsed} :
    parsePrefix? n input = some (record, rest) ↔
      record.WellFormed ∧ record.source = File.View.ofBytes (Bytes.ofList record.deparse) ∧
      record.deparse.length = n ∧ record.deparse ++ rest = input :=
  Silmaril.Proofs.Formats.Sqlite.Record.Stream.prefix_iff

theorem parsePrefix?_overrun {n : Nat} {input : List UInt8} (h : input.length < n) :
    parsePrefix? n input = none := by
  simp [parsePrefix?, Nat.not_le.mpr h]

/-- Exact admission by the local writer. The body-only early guard follows
from the budget for header and body together. -/
theorem Write.localWithLimit?_isSome (limit : Nat) (values : List Value) :
    (Write.localWithLimit? limit values).isSome ↔ Write.FitsLocalLimit limit values := by
  simp [Write.localWithLimit?, Write.FitsLocalLimit, guard, failure, bind, pure]
  grind

end Silmaril.Formats.Sqlite.Record
