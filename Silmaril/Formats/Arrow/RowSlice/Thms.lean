module

public import Silmaril.Formats.Arrow.RowSlice.Defs
import Silmaril.Proofs.Formats.Arrow.RowSlice.Laws

/-! Exact batch positions and ordered table observations for Arrow row slicing. -/

public section

namespace Silmaril.Formats.Arrow.RowSlice

open Silmaril.Relational

variable {Id Kind Error : Type*} {Value : Kind → Type*} {schema : Scan.Schema Id Kind}

/-- Each sliced batch denotes the corresponding interval of that batch's rows. -/
theorem rows_sliceBatch (window : Window) (batch : Events.Batch schema Value) :
    (sliceBatch window batch).toRows = window.select batch.toRows :=
  Proofs.Formats.Arrow.RowSlice.rows_sliceBatch window batch

/-- Account for rows in every preceding batch, then slice at the original
ordinal. An absent batch stays absent. -/
theorem getElem?_batches_sliceTrace (window : Window) (trace : Events.Trace schema Value Error)
    (ordinal : Nat) :
    (sliceTrace window trace).batches[ordinal]? =
      trace.batches[ordinal]?.map
        (sliceBatch (window.after ((trace.batches.take ordinal).map (·.rowCount)).sum)) :=
  Proofs.Formats.Arrow.RowSlice.getElem?_batches_sliceTrace window trace ordinal

/-- Slicing commutes with flattening the ordered rows of the completed prefix. -/
theorem rows_sliceTrace (window : Window) (trace : Events.Trace schema Value Error) :
    (sliceTrace window trace).rows = window.select trace.rows :=
  Proofs.Formats.Arrow.RowSlice.rows_sliceTrace window trace

@[simp] theorem termination_sliceTrace (window : Window) (trace : Events.Trace schema Value Error) :
    (sliceTrace window trace).termination = trace.termination := rfl

/-- Collection observes the unchanged schema, the exact ordered table interval,
and the original open error or terminal outcome. -/
theorem collect_sliceEvents (window : Window) (stream : Events.EventStream Id Value Error) :
    (sliceEvents window stream).collect = stream.collect.map (fun observation =>
      ⟨⟨observation.table.schema, window.select observation.table.rows⟩, observation.termination⟩) :=
  Proofs.Formats.Arrow.RowSlice.collect_sliceEvents window stream

end Silmaril.Formats.Arrow.RowSlice
