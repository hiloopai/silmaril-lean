module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events

open Silmaril.Formats.Arrow
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events

private theorem plain_length {buffers : Body.ColumnBuffers} {positions : List Nat} {column : Column}
    (wire : Body.CellsWire buffers positions column) : column.length = positions.length := by
  induction positions generalizing column with
  | nil => cases column <;> simp_all [Body.CellsWire]
  | cons pos rest ih =>
    cases column with
    | nil => exact False.elim wire
    | cons cell tail => simp [ih wire.2]

private theorem indices_length {signed : Bool} {width : Dictionary.IndexWidth} {bitmap data : KBytes}
    {positions : List Nat} {indices : Signed.Indices}
    (wire : Signed.IndexCellsWireWith signed width bitmap data positions indices) :
    indices.length = positions.length := by
  induction positions generalizing indices with
  | nil => cases indices <;> simp_all [Signed.IndexCellsWireWith]
  | cons pos rest ih =>
    cases indices with
    | nil => exact False.elim wire
    | cons cell tail => simp [ih wire.2]

private theorem expand_length {base : Column} {indices : Signed.Indices} {values : Column}
    (result : Signed.referenceExpand base indices = some values) : values.length = indices.length := by
  induction indices generalizing values with
  | nil =>
    have empty : [] = values := Option.some.inj result
    simp [← empty]
  | cons slot rest ih =>
    simp only [Signed.referenceExpand, List.mapM_cons] at result
    cases found : Signed.referenceCell base slot with
    | none => simp [found] at result
    | some cell =>
      cases tail : rest.mapM (Signed.referenceCell base) with
      | none => simp [found, tail] at result
      | some remaining =>
        simp [found, tail] at result
        subst values
        simp [ih tail]

private theorem column_length {α : Type} {bases : Values.Bases} {bytes : α → KBytes}
    {field : Dictionary.MixedValueField} {node : FieldNode} {descriptors : List α}
    {column : Values.ObservedColumn}
    (wire : Values.ColumnWireUsing bases bytes field node descriptors column) :
    (cells column).length = node.length := by
  cases field <;> cases column
  · obtain ⟨_, _, original⟩ := wire
    simpa [cells] using plain_length original.2.2.1
  · exact False.elim wire
  · exact False.elim wire
  · obtain ⟨_, _, _, _, _, original, _, expanded⟩ := wire
    simpa [cells, expand_length expanded] using indices_length original.2.2.1

private theorem columns_shape {α : Type} {bases : Values.Bases} {bytes : α → KBytes}
    {fields : List Dictionary.MixedValueField} {nodes : List FieldNode} {descriptors : List α}
    {batch : Values.Batch} (wire : Values.ColumnsWireUsing bases bytes fields nodes descriptors batch) :
    batch.length = fields.length ∧ (batch.map (List.length ∘ cells)) = nodes.map FieldNode.length := by
  induction wire with
  | nil => exact ⟨rfl, rfl⟩
  | cons column _ ih => simp [ih.1, ih.2, column_length column]

private theorem as_using {bases : Values.Bases} {body : KBytes} {fields : List Dictionary.MixedValueField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Values.Batch}
    (wire : Values.ColumnsWire bases body fields nodes descriptors batch) :
    Values.ColumnsWireUsing bases (Body.sliceBuffer body) fields nodes descriptors batch := by
  induction wire with
  | nil => exact .nil
  | cons column _ ih => exact .cons column ih

private theorem aligned_of_layout {α : Type} {bases : Values.Bases} {bytes : α → KBytes}
    {fields : List Dictionary.MixedValueField} {layout : List _root_.Silmaril.Formats.Arrow.Field} {metadata : RecordBatch}
    {bodyLength : Nat} {descriptors : List α} {batch : Values.Batch}
    (fits : metadata.Fits layout bodyLength)
    (wire : Values.ColumnsWireUsing bases bytes fields metadata.nodes descriptors batch) :
    Aligned fields batch := by
  obtain ⟨width, lengths⟩ := columns_shape wire
  have nodeLengths : ∀ node ∈ metadata.nodes, node.length = metadata.rowCount := by
    intro node member
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
    have hzip : i < (layout.zip metadata.nodes).length := by simp [fits.1] at hi ⊢; exact hi
    have fit := fits.2.2.1 _ (List.getElem_mem hzip)
    rw [List.getElem_zip, eq] at fit
    exact fit.1
  have columnLengths : ∀ column ∈ batch, (cells column).length = metadata.rowCount := by
    intro column member
    have mapped : (cells column).length ∈ batch.map (List.length ∘ cells) :=
      List.mem_map_of_mem member
    rw [lengths] at mapped
    obtain ⟨node, mem, length⟩ := List.mem_map.mp mapped
    rw [← length]
    exact nodeLengths node mem
  refine ⟨width, ?_⟩
  cases batch with
  | nil => simp
  | cons first rest =>
    simp only [rowCount, List.head?_cons, Option.map_some, Option.getD_some]
    intro column member
    rw [columnLengths _ member, columnLengths _ (List.mem_cons_self ..)]

theorem record_aligned {input : KBytes} {start : Nat} {fields : List Dictionary.MixedValueField}
    {bases : Values.Bases} {message : _root_.Silmaril.Formats.Arrow.Dictionary.BatchMessage} {batch : Values.Batch}
    (wire : Values.RecordWire input start fields bases message batch) : Aligned fields batch := by
  obtain ⟨_, _, _, fits, columns⟩ := wire
  exact aligned_of_layout fits (as_using columns)

theorem replacement_aligned {limits : Values.Replacement.Limits} {input : KBytes}
    {trace : Values.Replacement.Trace} (wire : Values.Replacement.TraceWire limits input trace)
    {batch : Values.Batch} (member : batch ∈ trace.events.filterMap replacementRecord) :
    Aligned trace.fields batch := by
  obtain ⟨event, member, selected⟩ := List.mem_filterMap.mp member
  cases event with
  | dictionary => cases selected
  | record generations batch' =>
    have equal : batch' = batch := Option.some.inj selected
    subst batch'
    obtain ⟨earlier, later, events⟩ := List.eq_append_cons_of_mem member
    obtain ⟨_, _, _, _, _, _, record⟩ := wire.record_at events.1
    exact record_aligned record

theorem strict_aligned {limits : Values.Limits} {input : KBytes} {trace : Values.Trace}
    (wire : Values.TraceWire limits input trace) {batch : Values.Batch} (member : batch ∈ trace.batches) :
    Aligned trace.fields batch := by
  obtain ⟨_, _, _, _, _, record⟩ := wire.batch_uses_schema member
  exact record_aligned record

theorem append_aligned {limits : Values.Delta.Limits} {input : KBytes} {trace : Values.Delta.Trace}
    (wire : Values.Delta.TraceWire limits input trace)
    {batch : Values.Batch} (member : batch ∈ trace.events.filterMap appendRecord) :
    Aligned trace.fields batch := by
  obtain ⟨event, member, selected⟩ := List.mem_filterMap.mp member
  cases event with
  | append => cases selected
  | record batch' =>
    have equal : batch' = batch := Option.some.inj selected
    subst batch'
    obtain ⟨earlier, later, events, _⟩ := List.eq_append_cons_of_mem member
    obtain ⟨_, _, _, _, _, record⟩ := wire.record_at events
    exact record_aligned record

variable {σ β ε τ ρ : Type} {spec : Values.Compressed.WireSpec σ β}

/-- Recover the ordinary metadata layout check from a codec's body witness. -/
def ChecksLayout (spec : Values.Compressed.WireSpec σ β) : Prop :=
  ∀ {input fields state structural size message logical},
    spec.body input fields state structural size message logical →
      message.metadata.Fits fields message.bodyLength

theorem lz4_checks_layout (limits : Values.Lz4.Limits) :
    ChecksLayout (Values.Lz4.Internal.spec limits) := by
  intro _ _ _ _ _ _ _ wire
  obtain ⟨_, length, _, fits, _⟩ := wire.original
  rwa [length] at fits

theorem zstd_checks_layout (limits : Values.Zstd.Limits) :
    ChecksLayout (Values.Zstd.Internal.spec limits) := by
  intro _ _ _ _ _ _ _ witness
  obtain ⟨_, wire⟩ := witness
  obtain ⟨_, _, length, _, fits, _⟩ := wire.original
  rwa [length] at fits

theorem compressed_record_aligned {profile : Values.Compressed.Profile σ β ε τ}
    {limits : Dictionary.Stream.Limits} {input : KBytes}
    {fields : List Dictionary.MixedValueField} {bases : Values.Bases}
    {perRow rows : Nat} {state : σ}
    {accepted : Signed.Internal.RecordStep Values.Batch σ}
    (checks : ChecksLayout spec)
    (wire : Values.Compressed.RecordWire profile spec limits input fields bases perRow rows state accepted) :
    Aligned fields accepted.batch := by
  obtain ⟨_, _, _, _, _, body, columns, _⟩ := wire
  exact aligned_of_layout (checks body) columns

theorem compressed_append_aligned {limits : Values.Compressed.Delta.Limits σ β ε τ ρ}
    {input : KBytes} {trace : Values.Compressed.Delta.Trace ε}
    (checks : ChecksLayout spec)
    (wire : Values.Compressed.Delta.TraceWire limits spec input trace)
    {batch : Values.Batch} (member : batch ∈ trace.events.filterMap appendRecord) :
    Aligned trace.fields batch := by
  obtain ⟨event, member, selected⟩ := List.mem_filterMap.mp member
  cases event with
  | append => cases selected
  | record batch' =>
    have equal : batch' = batch := Option.some.inj selected
    subst batch'
    obtain ⟨earlier, later, events, _⟩ := List.eq_append_cons_of_mem member
    obtain ⟨_, _, _, _, _, _, body, columns, _⟩ :=
      Values.Compressed.Delta.record_preserved wire events
    exact aligned_of_layout (checks body) columns

theorem compressed_replacement_aligned {profile : Values.Compressed.Replacement.Profile σ β ε τ ρ}
    {input : KBytes} {trace : Values.Compressed.Replacement.Trace ε}
    (checks : ChecksLayout spec)
    (wire : Values.Compressed.Replacement.TraceWire profile spec input trace)
    {batch : Values.Batch} (member : batch ∈ trace.events.filterMap replacementRecord) :
    Aligned trace.fields batch := by
  obtain ⟨event, member, selected⟩ := List.mem_filterMap.mp member
  cases event with
  | dictionary => cases selected
  | record generations batch' =>
    have equal : batch' = batch := Option.some.inj selected
    subst batch'
    obtain ⟨earlier, later, events, _⟩ := List.eq_append_cons_of_mem member
    obtain ⟨_, _, _, accepted, original, rfl⟩ :=
      Values.Compressed.Replacement.record_at wire events
    exact compressed_record_aligned checks original

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events
