module

import Silmaril.Formats.Arrow.Events.Projection.Thms

/-! Exact batch projection regressions, including a zero-row batch before a read error. -/

namespace Silmaril.Formats.Arrow.Events.ProjectionExamples

open Silmaril.Relational

private inductive Kind where
  | number
  | text

private def Value : Kind → Type
  | .number => Nat
  | .text => String

private def schema : Scan.Schema String Kind :=
  ⟨2, Fin.cases ("field", .number) (fun _ => ("field", .text))⟩

private def row (n : Nat) (s : Option String) : Scan.Row schema Value :=
  Fin.cases (some n) (fun _ => s)

private def group : Batch schema Value := AlignedColumns.ofRows [row 4 (some "payload"), row 8 none]
private def emptyGroup : Batch schema Value := AlignedColumns.ofRows []
private def trace : Trace schema Value Nat := ⟨[group, emptyGroup, group], .readError 7⟩

private def reordered : Scan.Projection schema := Scan.Projection.ofArray (#[1, 0, 1] : Array (Fin 2))
private def zeroWidth : Scan.Projection schema := Scan.Projection.ofArray #[]

example : (trace.scan reordered (fun _ => some true)).batches[0]?.map
      (fun batch => (batch.values (0 : Fin 3), batch.values (1 : Fin 3), batch.values (2 : Fin 3))) =
    some ([some "payload", none], [some (4 : Nat), some (8 : Nat)], [some "payload", none]) := by
  rw [Trace.getElem?_batches_scan_true]
  rfl

example : (trace.scan reordered (fun _ => some true)).batches[3]? = none := by
  rw [Trace.getElem?_batches_scan_true]
  rfl

example : (trace.scan zeroWidth (fun _ => some true)).batches.map (·.rowCount) = [2, 0, 2] :=
  trace.rowCounts_scan_true zeroWidth

example : List.IsPrefix [zeroWidth.projectColumns group, zeroWidth.projectColumns emptyGroup]
    (trace.scan zeroWidth (fun _ => some true)).batches :=
  trace.scan_true_prefix zeroWidth (batches := [group, emptyGroup]) ⟨[group], rfl⟩

example : (trace.scan zeroWidth (fun _ => some true)).termination = .readError 7 :=
  trace.termination_scan zeroWidth _

#print axioms Trace.scan_true
#print axioms Trace.getElem?_batches_scan_true
#print axioms Trace.rowCounts_scan_true
#print axioms Trace.scan_true_prefix

end Silmaril.Formats.Arrow.Events.ProjectionExamples
