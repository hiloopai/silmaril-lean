module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Thms
import Silmaril.Formats.Parquet.FlatColumn.Thms
import Mathlib.Data.List.Forall2
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

theorem readBound_wire {snapshot : Snapshot.Checked} {limits : Int32ByteArrayGroup.Limits} {index : Nat}
    {bound : Ordered.Bound snapshot} {slots : List (Option (Value bound.column.2))}
    (read : readBound limits index bound = .ok slots) :
    ∃ group, ColumnWire limits index group bound.column bound.binding slots := by
  obtain ⟨⟨name, kind⟩, binding⟩ := bound
  cases kind with
  | int32 layout =>
    unfold readBound at read
    cases codec : chunkCodec snapshot index binding.columnOrdinal with
    | error _ => simp [codec, bind, Except.bind] at read
    | ok codec' =>
      cases column : FlatColumn.readColumnFor codec'.profile binding limits.column
          Plain.ByteArray.File.policy (decodeInt32 limits layout codec') index with
      | error _ => simp [codec, column, bind, Except.bind, Except.mapError] at read
      | ok values =>
        simp only [codec, column, bind, Except.bind, Except.mapError] at read
        have same : values = slots := Except.ok.inj read
        subst same
        obtain ⟨group, wire⟩ := FlatColumn.readColumnFor_checked_wire column
        exact ⟨group, codec', wire⟩
  | byteArray layout =>
    unfold readBound at read
    cases codec : chunkCodec snapshot index binding.columnOrdinal with
    | error _ => simp [codec, bind, Except.bind] at read
    | ok codec' =>
      cases column : FlatColumn.readColumnFor codec'.profile binding limits.column
          Plain.ByteArray.File.policy (Int32ByteArrayGroup.decodeByteArray limits layout) index with
      | error _ => simp [codec, column, bind, Except.bind, Except.mapError] at read
      | ok values =>
        simp only [codec, column, bind, Except.bind, Except.mapError] at read
        have same : values = slots := Except.ok.inj read
        subst same
        obtain ⟨group, wire⟩ := FlatColumn.readColumnFor_checked_wire column
        exact ⟨group, codec', wire⟩

theorem ColumnWire_groupAt {snapshot : Snapshot.Checked} {limits : Int32ByteArrayGroup.Limits}
    {index : Nat} {group : Footer.RowGroup} {column : String × Kind}
    {binding : FlatColumn.Binding snapshot (Ordered.selection column)}
    {slots : List (Option (Value column.2))}
    (wire : ColumnWire limits index group column binding slots) :
    snapshot.groupAt index = some group := by
  obtain ⟨name, kind⟩ := column
  cases kind with
  | int32 =>
    obtain ⟨_, _, _, _, _, located, _⟩ := wire
    exact located
  | byteArray =>
    obtain ⟨_, _, _, _, _, located, _⟩ := wire
    exact located

theorem readGroup_wire {checked : Ordered.Checked} {limits : Int32ByteArrayGroup.Limits} {index : Nat}
    {columns : Scan.Columns checked.schema Value}
    (read : readGroup checked limits index = .ok columns) :
    ∃ group, checked.snapshot.groupAt index = some group ∧
      columns.rowCount = group.numRows.toNat ∧
      ∀ i, ColumnWire limits index group (checked.schema.kind i) (checked.binding i)
        (columns.values i) := by
  unfold readGroup at read
  cases found : checked.snapshot.groupAt index with
  | none => simp [found, throw, throwThe, MonadExceptOf.throw] at read
  | some group =>
    simp only [found, bind, Except.bind] at read
    cases sequenced : Ordered.sequenceFin
        (β := fun i => List (Option (Value (checked.schema.kind i).2)))
        (fun i => readBound limits index (checked.bound.get i)) with
    | error _ => simp [sequenced] at read
    | ok values =>
      simp only [sequenced] at read
      split at read
      · simp only [pure, Except.pure, Except.ok.injEq] at read
        subst read
        refine ⟨group, rfl, rfl, fun i => ?_⟩
        obtain ⟨group', wire⟩ := readBound_wire (Ordered.sequenceFin_ok sequenced i)
        have same : group' = group :=
          Option.some.inj ((ColumnWire_groupAt wire).symm.trans found)
        subst same
        exact wire
      · simp [throw, throwThe, MonadExceptOf.throw] at read

/-- The codec derivation built from a successful open and complete group read. -/
def derivation_of_read {limits : Int32ByteArrayGroup.Limits} {source : Silmaril.Formats.Bytes}
    {checked : Ordered.Checked} {groups : List (Scan.Columns checked.schema Value)}
    (opened : Ordered.openFile limits source = .ok checked)
    (read : (List.range checked.snapshot.groupCount).mapM (readGroup checked limits) = .ok groups) :
    Derivation limits source ⟨checked.schema, (groups.map AlignedColumns.toRows).flatten⟩ :=
  have paired : List.Forall₂ (fun index columns => readGroup checked limits index = .ok columns)
      (List.range checked.snapshot.groupCount) groups :=
    (List.mapM_eq_ok_iff_forall₂).mp read
  have groupCount : groups.length = checked.snapshot.groupCount :=
    paired.length_eq.symm.trans List.length_range
  { snapshot := checked.snapshot
    checked := Ordered.openFile_snapshot opened
    root := checked.root
    leaves := checked.leaves
    shape := checked.shape
    flat := checked.flat
    coverage := checked.boundLength.symm
    bindings := checked.binding
    positions := fun i => checked.positions i.val i.isLt
    groups := groups
    groupCount := groupCount
    groupWire := fun index bound =>
      readGroup_wire (by
        simpa using paired.get (by simpa [groupCount] using bound) bound)
    rows := rfl }

theorem readFile_valid {limits : Int32ByteArrayGroup.Limits} {source : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (read : readFile limits source = .ok table) :
    Ordered.Codec.valid source table := by
  unfold readFile at read
  cases opened : Ordered.openFile limits source with
  | error _ => simp [opened, bind, Except.bind, Except.mapError] at read
  | ok checked =>
    cases groupsRead : (List.range checked.snapshot.groupCount).mapM (readGroup checked limits) with
    | error _ => simp [opened, groupsRead, bind, Except.bind, Except.mapError] at read
    | ok groups =>
      simp only [opened, groupsRead, bind, Except.bind, Except.mapError, pure, Except.pure,
        Except.ok.injEq] at read
      subst read
      exact ⟨limits, ⟨derivation_of_read opened groupsRead⟩⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec
