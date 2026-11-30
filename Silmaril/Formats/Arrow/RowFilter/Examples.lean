module

import Silmaril.Formats.Arrow.RowFilter.Thms
meta import Silmaril.Formats.Arrow.RowFilter.Defs

namespace Silmaril.Formats.Arrow.RowFilter

open Silmaril.Relational

private def source : Scan.Schema String FieldType :=
  ⟨2, Fin.cases ("key", .int32) (fun _ => ("key", .utf8))⟩

private def row (key : Option Int32) (text : Option String) : Scan.Row source Scalar :=
  Fin.cases key (fun _ => text)

private def keyPosition : Fin source.width := (0 : Fin 2)
private def textPosition : Fin source.width := (1 : Fin 2)
private def signed : Predicate source := .int32Lt ⟨keyPosition, rfl⟩ 0
private def text : Predicate source := .utf8Eq ⟨textPosition, rfl⟩ ""
private def missing : Predicate source := .isNull keyPosition
private def kept : Scan.Row source Scalar := row (some (-2147483648)) none

private def exampleTrace (outcome : Events.Termination Nat) : Events.Trace source Scalar Nat :=
  ⟨[AlignedColumns.ofRows [kept, row none (some ""), kept],
    AlignedColumns.ofRows [],
    AlignedColumns.ofRows [row (some 2147483647) (some "雪")]], outcome⟩

#guard signed.eval (row none (some "")) == none
#guard text.eval (row none none) == none
#guard text.eval (row none (some "")) == some true
#guard missing.eval (row none (some "")) == some true

#guard Id.run do
  let filtered := filterTrace signed (exampleTrace (.readError 9))
  let keys : List (Option Int32) := filtered.rows.map (· keyPosition)
  return filtered.batches.map (·.rowCount) == [2, 0, 0] &&
    keys == [some (-2147483648), some (-2147483648)] &&
    filtered.termination == .readError 9

#guard (filterTrace (.constant none) (exampleTrace .eos)).batches.map (·.rowCount) == [0, 0, 0]
#guard (filterTrace (.constant (some false)) (exampleTrace .closed)).termination == .closed
#guard (filterTrace signed (exampleTrace (.closeError 42))).termination == .closeError 42
#guard match filterEvents (.error 7 : Events.EventStream String Scalar Nat) (fun _ => .constant none) with
  | .error 7 => true
  | _ => false

#print axioms filterBatch_ofRows
#print axioms getElem?_batches_filterTrace
#print axioms getElem?_batches_project_filterTrace
#print axioms rows_filterTrace
#print axioms termination_filterTrace
#print axioms collect_filterEvents

end Silmaril.Formats.Arrow.RowFilter
