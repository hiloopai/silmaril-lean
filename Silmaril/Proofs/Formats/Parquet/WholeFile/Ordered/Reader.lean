module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs
import Silmaril.Formats.Parquet.FlatColumn.Thms
import Mathlib.Data.List.Forall2
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered

theorem sequenceFin_ok {ε : Type} : {n : Nat} → {β : Fin n → Type} →
    {f : (i : Fin n) → Except ε (β i)} → {g : (i : Fin n) → β i} →
    sequenceFin f = .ok g → ∀ i, f i = .ok (g i)
  | 0, _, _, _, _, i => i.elim0
  | n + 1, β, f, g, read, i => by
    unfold sequenceFin at read
    cases head : f 0 with
    | error _ => simp [head, bind, Except.bind] at read
    | ok x =>
      cases tail : sequenceFin (fun i : Fin n => f i.succ) with
      | error _ => simp [head, tail, bind, Except.bind] at read
      | ok rest =>
        simp only [head, tail, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at read
        subst read
        cases i using Fin.cases with
        | zero => exact head
        | succ j => exact sequenceFin_ok tail j

theorem openFile_snapshot {limits : Int32ByteArrayGroup.Limits} {source : Silmaril.Formats.Bytes} {checked : Checked}
    (opened : openFile limits source = .ok checked) :
    Snapshot.check (Failure := Unit) limits.snapshot source = .ok checked.snapshot := by
  unfold openFile at opened
  split at opened
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at opened
  cases snap : (Snapshot.check (Failure := Unit) limits.snapshot source) with
  | error _ => simp [snap, Except.mapError, bind, Except.bind] at opened
  | ok snapshot =>
    simp only [snap, Except.mapError, bind, Except.bind] at opened
    suffices same : checked.snapshot = snapshot by rw [same]
    split at opened
    · simp [throw, throwThe, MonadExceptOf.throw] at opened
    · split at opened
      · rename_i root leaves _ _
        cases bound : List.mapM (fun x => bindLeaf snapshot x.2 x.1) leaves.zipIdx with
        | error _ => simp [bound] at opened
        | ok b =>
          simp only [bound] at opened
          split at opened
          · simp only [pure, Except.pure, Except.ok.injEq] at opened
            rw [← opened]
          · simp [throw, throwThe, MonadExceptOf.throw] at opened
      · simp [throw, throwThe, MonadExceptOf.throw] at opened

theorem Bound.read_wire {snapshot : Snapshot.Checked} {limits : Int32ByteArrayGroup.Limits} {index : Nat}
    {bound : Bound snapshot} {slots : List (Option (Value bound.column.2))}
    (read : bound.read limits index = .ok slots) :
    ∃ group, Ordered.ColumnWire limits index group bound.column bound.binding slots := by
  obtain ⟨⟨name, kind⟩, binding⟩ := bound
  cases kind with
  | int32 layout =>
    unfold Bound.read at read
    cases column : FlatColumn.readColumn binding limits.column Plain.ByteArray.File.policy
        (Int32ByteArrayGroup.decodeInt32 limits layout) index with
    | error _ => simp [column, Except.mapError] at read
    | ok values =>
      simp only [column, Except.mapError] at read
      have same : values = slots := Except.ok.inj read
      subst same
      exact FlatColumn.readColumn_wire column
  | byteArray layout =>
    unfold Bound.read at read
    cases column : FlatColumn.readColumn binding limits.column Plain.ByteArray.File.policy
        (Int32ByteArrayGroup.decodeByteArray limits layout) index with
    | error _ => simp [column, Except.mapError] at read
    | ok values =>
      simp only [column, Except.mapError] at read
      have same : values = slots := Except.ok.inj read
      subst same
      exact FlatColumn.readColumn_wire column

theorem ColumnWire_groupAt {snapshot : Snapshot.Checked} {limits : Int32ByteArrayGroup.Limits}
    {index : Nat} {group : Footer.RowGroup} {column : String × Kind}
    {binding : FlatColumn.Binding snapshot (selection column)} {slots : List (Option (Value column.2))}
    (wire : Ordered.ColumnWire limits index group column binding slots) :
    snapshot.groupAt index = some group := by
  obtain ⟨name, kind⟩ := column
  cases kind with
  | int32 => exact wire.choose_spec.choose_spec.choose_spec.choose_spec.1
  | byteArray => exact wire.choose_spec.choose_spec.choose_spec.choose_spec.1

theorem readGroup_wire {checked : Checked} {limits : Int32ByteArrayGroup.Limits} {index : Nat}
    {columns : Scan.Columns checked.schema Value}
    (read : checked.readGroup limits index = .ok columns) :
    ∃ group, checked.snapshot.groupAt index = some group ∧
      columns.rowCount = group.numRows.toNat ∧
      ∀ i, Ordered.ColumnWire limits index group (checked.schema.kind i) (checked.binding i)
        (columns.values i) := by
  unfold Checked.readGroup at read
  cases found : checked.snapshot.groupAt index with
  | none => simp [found, throw, throwThe, MonadExceptOf.throw] at read
  | some group =>
    simp only [found, bind, Except.bind] at read
    cases sequenced : sequenceFin (β := fun i => List (Option (Value (checked.schema.kind i).2)))
        (fun i => (checked.bound.get i).read limits index) with
    | error _ => simp [sequenced] at read
    | ok values =>
      simp only [sequenced] at read
      split at read
      · simp only [pure, Except.pure, Except.ok.injEq] at read
        subst read
        refine ⟨group, rfl, rfl, fun i => ?_⟩
        obtain ⟨group', wire⟩ := Bound.read_wire (sequenceFin_ok sequenced i)
        have same : group' = group :=
          Option.some.inj ((ColumnWire_groupAt wire).symm.trans found)
        subst same
        exact wire
      · simp [throw, throwThe, MonadExceptOf.throw] at read

/-- The ordered derivation built from a successful open and complete group read. -/
def derivation_of_read {limits : Int32ByteArrayGroup.Limits} {source : Silmaril.Formats.Bytes}
    {checked : Checked} {groups : List (Scan.Columns checked.schema Value)}
    (opened : openFile limits source = .ok checked)
    (read : (List.range checked.snapshot.groupCount).mapM (checked.readGroup limits) = .ok groups) :
    Derivation limits source ⟨checked.schema, (groups.map AlignedColumns.toRows).flatten⟩ :=
  have paired : List.Forall₂ (fun index columns => checked.readGroup limits index = .ok columns)
      (List.range checked.snapshot.groupCount) groups :=
    (List.mapM_eq_ok_iff_forall₂).mp read
  have groupCount : groups.length = checked.snapshot.groupCount :=
    paired.length_eq.symm.trans List.length_range
  { snapshot := checked.snapshot
    checked := openFile_snapshot opened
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

/-- Soundness: a successful read is an ordered derivation of the read table. -/
theorem readFile_valid {limits : Int32ByteArrayGroup.Limits} {source : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (read : readFile limits source = .ok table) :
    Ordered.valid source table := by
  unfold readFile at read
  cases opened : openFile limits source with
  | error _ => simp [opened, bind, Except.bind] at read
  | ok checked =>
    cases groupsRead : (List.range checked.snapshot.groupCount).mapM (checked.readGroup limits) with
    | error _ => simp [opened, groupsRead, bind, Except.bind] at read
    | ok groups =>
      simp only [opened, groupsRead, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at read
      subst read
      exact ⟨limits, ⟨derivation_of_read opened groupsRead⟩⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered
