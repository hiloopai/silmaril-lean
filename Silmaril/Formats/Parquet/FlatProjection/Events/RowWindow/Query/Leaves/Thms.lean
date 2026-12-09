module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Defs
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Thms
import Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Thms

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves

open Silmaril.Relational
open FlatColumn.Window
open Snapshot.FlatInt32.Pruning (Comparison)
open Arrow.RowSlice (Window)

variable {limits : Limits} {snapshot : Snapshot.Checked} {group : Nat}

theorem sequence_each_ok {ε : Type} {n : Nat} {α : Fin n → Type}
    {read : (i : Fin n) → Except ε (α i)} {values : (i : Fin n) → α i}
    (ran : sequence read = .ok values) : ∀ i, read i = .ok (values i) := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    cases first : read 0 with
    | error cause => simp [sequence, first, Bind.bind, Except.bind] at ran
    | ok head =>
      cases rest : sequence (fun i : Fin n => read i.succ) with
      | error cause => simp [sequence, first, rest, Bind.bind, Except.bind] at ran
      | ok tail =>
        have shape : values = Fin.cases head tail := by
          simpa [sequence, first, rest, Bind.bind, Except.bind, Pure.pure, Except.pure] using ran.symm
        intro i
        cases i using Fin.cases with
        | zero => simpa [shape] using first
        | succ j =>
          simpa [shape] using ih rest j

theorem sequence_each_indexed {ε : Type} {n : Nat} {α : Fin n → Type}
    {read : (i : Fin n) → Except ε (α i)} {columns expected : (i : Fin n) → α i}
    (ran : sequence read = .ok columns)
    (each : ∀ i, read i = .ok (expected i)) :
    ∀ i, columns i = expected i := by
  intro i
  have observed := sequence_each_ok ran i
  exact Except.ok.inj (observed.symm.trans (each i))

theorem group_readWindow_values {limits : Query.Limits} {checked : Events.Checked}
    {predicate : Internal.Predicate checked}
    (group : Internal.Group limits checked predicate)
    {budget : FlatColumn.Window.Selective.Limits} {window : Window}
    {output : Internal.WindowResult checked}
    (ran : group.readWindow budget window = .ok output) :
    ∃ columns, group.readColumns budget window = .ok columns ∧
      (output.1.values = fun i => (columns i).1.val) ∧
      output.2 = List.ofFn (fun i => (columns i).2) := by
  unfold Internal.Group.readWindow at ran
  cases gathered : group.readColumns budget window with
  | error cause => simp [gathered] at ran
  | ok columns =>
    simp only [gathered, Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
    cases ran
    exact ⟨columns, rfl, rfl, rfl⟩


/-- The Int32 branch of the public leaf executor is exactly the selected
    slice and retains the original page callback ordinals. -/
/- The bridge deliberately takes a row-window witness. The witness is the
   checked per-leaf readback obligation, while the theorem itself compares
   the resulting logical scan with the ordinary full scan. -/
theorem scan_batches_equivalent {limits : Limits} (prepared : Prepared limits)
    {comparison : Comparison} {value : Int32} {selection : Selection}
    {batches full : List (Batch prepared.checked)}
    (full_trace : prepared.checked.trace limits.group.reader = ⟨full, .eos⟩)
    (rows :
      ((batches.map prepared.logical.batch).flatMap (·.toRows)).filter
          (fun row => (Logical.int32Predicate ⟨0, comparison, value⟩ prepared.logical.schema row).getD false) =
        ((full.map prepared.logical.batch).flatMap (·.toRows)).filter
          (fun row => (Logical.int32Predicate ⟨0, comparison, value⟩ prepared.logical.schema row).getD false)) :
    Arrow.Events.EventStream.Equivalent
      (Logical.scanInt32 (prepared.normalize batches) ⟨0, comparison, value⟩ selection)
      (prepared.reference comparison value selection) := by
  have normalized : Logical.bind prepared.checked.schema = .ok prepared.logical :=
    prepared.normalized
  have normalize_exact (source : List (Batch prepared.checked)) :
      prepared.normalize source = Logical.ofParquet
        (.ok ⟨prepared.checked.schema, ⟨source, .eos⟩⟩) := by
    simp [Prepared.normalize, Logical.ofParquet, normalized, Logical.mapTermination]
  rw [normalize_exact batches]
  simp [Prepared.reference, full_trace, Logical.ofParquet, normalized,
    Logical.mapTermination]
  unfold Arrow.Events.EventStream.Equivalent
  rw [Logical.collect_scanInt32, Logical.collect_scanInt32]
  simp only [Except.map]
  simp only [Arrow.Events.EventStream.collect, Arrow.Events.Trace.collect,
    Except.map, Scan.select, Scan.Projection.project]
  simp [Arrow.Events.Trace.rows, rows]

theorem run_equivalent_of_rows {limits : Limits} (prepared : Prepared limits)
    {budget : FlatColumn.Window.Selective.Limits}
    {comparison : Comparison} {value : Int32} {selection : Selection}
    {result : Result} {batches full : List (Batch prepared.checked)}
    (_ran : prepared.run budget comparison value selection = .ok result)
    (executor : result.stream =
      Logical.scanInt32 (prepared.normalize batches) ⟨0, comparison, value⟩ selection)
    (full_trace : prepared.checked.trace limits.group.reader = ⟨full, .eos⟩)
    (rows :
      ((batches.map prepared.logical.batch).flatMap (·.toRows)).filter
          (fun row => (Logical.int32Predicate ⟨0, comparison, value⟩ prepared.logical.schema row).getD false) =
        ((full.map prepared.logical.batch).flatMap (·.toRows)).filter
          (fun row => (Logical.int32Predicate ⟨0, comparison, value⟩ prepared.logical.schema row).getD false)) :
    Arrow.Events.EventStream.Equivalent result.stream
      (prepared.reference comparison value selection) := by
  rw [executor]
  exact scan_batches_equivalent prepared full_trace rows


theorem leaf_int32_read_exact {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩}
    {plan : Selective.Prepared binding (Internal.ColumnLimits limits.group)
      Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeInt32 limits.group.reader.primitive.column layout) group}
    {budget : FlatColumn.Window.Selective.Limits} {window : Window}
    {raw : List (Option Int32)} {output : Internal.Slots (.int32 name layout binding)}
    (full : FlatColumn.readColumn binding (Internal.ColumnLimits limits.group)
      Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeInt32 limits.group.reader.primitive.column layout) group = .ok raw)
    (ran : Internal.Leaf.read 0 budget window (Internal.Leaf.int32 plan) = .ok output) :
    output = (window.select raw, (Selective.pieces window 0 plan.pages).map Selective.Piece.ordinal) := by
  unfold Internal.Leaf.read at ran
  cases physical : plan.read budget [window] with
  | error cause => simp [physical, Except.mapError, Bind.bind, Except.bind] at ran
  | ok parts =>
    obtain ⟨decoded, decodedFull, observed⟩ := plan.read_exact physical
    have same : decoded = raw := by
      exact Except.ok.inj (decodedFull.symm.trans full)
    subst raw
    simp [physical, observed, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at ran
    exact ran.symm

/-- The UTF-8 branch first applies the checked nullable decoder, then selects
    the same source slots and callback ordinals. -/
theorem leaf_utf8_read_exact {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding snapshot ⟨name, .byteArray, layout⟩}
    {annotation : Plain.ByteArray.Utf8.Annotation}
    {plan : Selective.Prepared binding (Internal.ColumnLimits limits.group)
      Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeByteArray limits.group.reader.primitive.column layout) group}
    {budget : FlatColumn.Window.Selective.Limits} {window : Window}
    {raw : List (Option Bytes)} {texts : List (Option String)}
    {output : Internal.Slots (.utf8 name layout binding annotation)}
    (full : FlatColumn.readColumn binding (Internal.ColumnLimits limits.group)
      Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeByteArray limits.group.reader.primitive.column layout) group = .ok raw)
    (decoded : Plain.ByteArray.Utf8.decodeSlots group raw = .ok texts)
    (sliced : Plain.ByteArray.Utf8.decodeSlots group (window.select raw) =
      .ok (window.select texts))
    (ran : Internal.Leaf.read 0 budget window (Internal.Leaf.utf8 plan) = .ok output) :
    output = (window.select texts, (Selective.pieces window 0 plan.pages).map Selective.Piece.ordinal) := by
  unfold Internal.Leaf.read at ran
  cases physical : plan.read budget [window] with
  | error cause => simp [physical, Except.mapError, Bind.bind, Except.bind] at ran
  | ok parts =>
    obtain ⟨bytes, bytesFull, observed⟩ := plan.read_exact physical
    have same : bytes = raw := Except.ok.inj (bytesFull.symm.trans full)
    subst raw
    simp [physical, observed, sliced, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at ran
    exact ran.symm

def LeafReadback {limits : Query.Limits} {checked : Events.Checked}
    {predicate : Internal.Predicate checked} (group : Internal.Group limits checked predicate)
    (budget : FlatColumn.Window.Selective.Limits) (window : Window) (batch : Batch checked) : Prop :=
  ∀ i : Fin checked.width,
    (group.leaves i).read i.val budget window = .ok
      (window.select (batch.values i),
        (Selective.pieces window 0 (group.leaves i).pages).map Selective.Piece.ordinal)

theorem group_readWindow_values_readback {limits : Limits} {checked : Events.Checked}
    {predicate : Internal.Predicate checked} (group : Internal.Group limits.group checked predicate)
    {budget : FlatColumn.Window.Selective.Limits} {window : Window} {batch : Batch checked}
    (readback : LeafReadback group budget window batch)
    {output : Internal.WindowResult checked}
    (ran : group.readWindow budget window = .ok output) :
    (∀ i, output.1.values i = window.select (batch.values i)) ∧
      output.2 = List.ofFn (fun i =>
        (Selective.pieces window 0 (group.leaves i).pages).map Selective.Piece.ordinal) := by
  obtain ⟨columns, gathered, values, callbacks⟩ := group_readWindow_values group ran
  unfold Internal.Group.readColumns at gathered
  have indexed := sequence_each_ok gathered
  constructor
  · intro i
    rw [values]
    have one := indexed i
    dsimp at one
    rw [readback i] at one
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at one
    split at one
    · simpa using (congrArg (fun value => value.1.val) (Except.ok.inj one)).symm
    · cases one
  · rw [callbacks]
    have eachCallbacks : ∀ i, (columns i).2 =
        (Selective.pieces window 0 (group.leaves i).pages).map Selective.Piece.ordinal := by
      intro i
      have one := indexed i
      dsimp at one
      rw [readback i] at one
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at one
      split at one
      · exact (congrArg (fun value => value.2) (Except.ok.inj one)).symm
      · cases one
    exact congrArg List.ofFn (funext eachCallbacks)

theorem group_readWindow_rowCount {limits : Query.Limits} {checked : Events.Checked}
    {predicate : Internal.Predicate checked} (group : Internal.Group limits checked predicate)
    {budget : FlatColumn.Window.Selective.Limits} {window : Window}
    {output : Internal.WindowResult checked}
    (ran : group.readWindow budget window = .ok output) :
    output.1.rowCount = window.length := by
  unfold Internal.Group.readWindow at ran
  let each : (i : Fin checked.width) →
      Except Leaves.Error (Column (checked.schema.kind i).2 window.length × List Nat) := fun i => do
    let (slots, callbacks) ← (group.leaves i).read i.val budget window
    if exact : slots.length = window.length then return (⟨slots, exact⟩, callbacks)
    else throw (.alignment group.ordinal i.val (checked.bindings i).ordinal)
  change (sequence each).map (fun columns =>
    (⟨window.length, fun i => (columns i).1.val, fun i => (columns i).1.property⟩,
      List.ofFn fun i => (columns i).2)) = .ok output at ran
  cases gathered : sequence each with
  | error cause => simp only [gathered, Except.map, reduceCtorEq] at ran
  | ok columns =>
    simp only [gathered, Except.map, Except.ok.injEq] at ran
    cases ran
    rfl

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves
