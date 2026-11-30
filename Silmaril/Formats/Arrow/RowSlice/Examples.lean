module

import Silmaril.Formats.Arrow.RowSlice.Thms
import Silmaril.Formats.Arrow.RowFilter.Defs
meta import Silmaril.Formats.Arrow.RowSlice.Defs
meta import Silmaril.Formats.Arrow.RowFilter.Defs

namespace Silmaril.Formats.Arrow.RowSlice

open Silmaril.Relational
open RowFilter (Scalar)

private def schema : Scan.Schema String FieldType :=
  ⟨2, Fin.cases ("value", .int32) (fun _ => ("value", .utf8))⟩

private def row (number : Option Int32) (text : Option String) : Scan.Row schema Scalar :=
  Fin.cases number (fun _ => text)

private def duplicate := row (some (-2147483648)) none

private def trace (termination : Events.Termination Nat) : Events.Trace schema Scalar Nat :=
  ⟨[AlignedColumns.ofRows [row (some 7) (some "before"), duplicate],
    AlignedColumns.ofRows [],
    AlignedColumns.ofRows [duplicate, row none (some "雪"), row (some 2) (some "")],
    AlignedColumns.ofRows [row (some 3) none, row (some 2147483647) (some "after")]], termination⟩

private def observe (rows : Scan.Table schema Scalar) : List (Option Int32 × Option String) :=
  rows.map fun row => (row (0 : Fin 2), row (1 : Fin 2))

#guard Id.run do
  let sliced := sliceTrace ⟨1, 4⟩ (trace (.readError 9))
  return sliced.batches.map (·.rowCount) == [1, 0, 3, 0] &&
    observe sliced.rows == [(some (-2147483648), none), (some (-2147483648), none),
      (none, some "雪"), (some 2, some "")] &&
    sliced.termination == .readError 9

#guard (sliceTrace ⟨2, 99⟩ (trace .eos)).batches.map (·.rowCount) == [0, 0, 3, 2]
#guard (sliceTrace ⟨1, 0⟩ (trace .closed)).batches.map (·.rowCount) == [0, 0, 0, 0]
#guard (sliceTrace ⟨7, 1⟩ (trace .eos)).batches.map (·.rowCount) == [0, 0, 0, 0]
#guard (sliceTrace ⟨8, 1⟩ (trace (.closeError 8))).termination == .closeError 8

#guard match sliceEvents ⟨0, 0⟩ (.error 7 : Events.EventStream String Scalar Nat) with
  | .error 7 => true
  | _ => false

private def zeroWidth : Scan.Schema String FieldType := ⟨0, Fin.elim0⟩

private def zeroWidthBatch (rows : Nat) : Events.Batch zeroWidth Scalar :=
  ⟨rows, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

#guard Id.run do
  let source : Events.Trace zeroWidth Scalar Nat :=
    ⟨[zeroWidthBatch 3, zeroWidthBatch 0, zeroWidthBatch 2], .eos⟩
  let sliced := sliceTrace ⟨2, 2⟩ source
  return sliced.batches.map (·.rowCount) == [1, 0, 1] && sliced.rows.length == 2

#print axioms rows_sliceBatch
#print axioms getElem?_batches_sliceTrace
#print axioms rows_sliceTrace
#print axioms termination_sliceTrace
#print axioms collect_sliceEvents

end Silmaril.Formats.Arrow.RowSlice
