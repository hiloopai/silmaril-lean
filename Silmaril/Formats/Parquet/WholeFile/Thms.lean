module

public import Silmaril.Formats.Parquet.WholeFile.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Thms
import Silmaril.Semantics.Relational.FormatRelation.Thms
import Batteries.Data.List.Lemmas
public import Mathlib.Data.List.Forall2

/-! Soundness and profile laws for the declarative whole-file clause. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile

open Silmaril.Relational
open Silmaril.Formats.Parquet.Int32ByteArrayGroup


theorem derivation_snapshot {limits : Limits} {derivation : Derivation limits} :
    Snapshot.check (Failure := Unit) limits.snapshot derivation.bytes = .ok derivation.checked.snapshot := by
  exact (openFile_snapshot derivation.opened).1

theorem openFileOrdered_opened {limits : Limits} {source : Silmaril.Formats.Bytes}
    {int32 byteArray : Field} {checked : Checked int32 byteArray}
    (ordered : openFileOrdered limits source int32 byteArray = .ok checked) :
    openFile limits source int32 byteArray = .ok checked := by
  unfold openFileOrdered at ordered
  cases opened : openFile limits source int32 byteArray with
  | error reason => simp [opened] at ordered
  | ok checked' =>
    rw [opened] at ordered
    by_cases hleft : checked'.int32Binding.columnOrdinal = 0
    · by_cases hright : checked'.byteArrayBinding.columnOrdinal = 1
      · simp [hleft, hright] at ordered
        simp [ordered] at opened ⊢
      · simp [hleft, hright] at ordered
    · simp [hleft] at ordered

theorem openFileOrdered_bindings {limits : Limits} {source : Silmaril.Formats.Bytes}
    {int32 byteArray : Field} {checked : Checked int32 byteArray}
    (ordered : openFileOrdered limits source int32 byteArray = .ok checked) :
    checked.int32Binding.columnOrdinal = 0 ∧ checked.byteArrayBinding.columnOrdinal = 1 := by
  have opened := openFileOrdered_opened ordered
  unfold openFileOrdered at ordered
  rw [opened] at ordered
  by_cases hleft : checked.int32Binding.columnOrdinal = 0
  · by_cases hright : checked.byteArrayBinding.columnOrdinal = 1
    · exact ⟨hleft, hright⟩
    · simp [hleft, hright] at ordered
  · simp [hleft] at ordered

theorem derivation_group_count {limits : Limits} {derivation : Derivation limits} :
    derivation.groups.length = derivation.checked.snapshot.groupCount :=
  derivation.groupCount

theorem derivation_group_wire {limits : Limits} {derivation : Derivation limits}
    (index : Nat) (bound : index < derivation.checked.snapshot.groupCount) :
    ∃ rows, derivation.groups[index]? = some rows ∧
      GroupWire derivation.checked limits index rows :=
  derivation.groupWire index bound

def derivation_of_complete_read
    {limits : Limits} {source : Silmaril.Formats.Bytes} {int32 byteArray : Field}
    {checked : Checked int32 byteArray} {groups : List (List Row)}
    (openedPlain : openFile limits source int32 byteArray = .ok checked)
    (opened : openFileOrdered limits source int32 byteArray = .ok checked)
    (allLeaves : checked.snapshot.metadata.schema.length = 3)
    (orderedBindings : checked.int32Binding.columnOrdinal = 0 ∧
      checked.byteArrayBinding.columnOrdinal = 1)
    (read : (List.range checked.snapshot.groupCount).mapM
      (checked.readGroup limits) = .ok groups) :
    Derivation limits := by
  have paired : List.Forall₂
      (fun index rows => checked.readGroup limits index = .ok rows)
      (List.range checked.snapshot.groupCount) groups :=
    (List.mapM_eq_ok_iff_forall₂).mp read
  have groupCount : groups.length = checked.snapshot.groupCount := by
    exact paired.length_eq.symm.trans List.length_range
  have groupWire : ∀ index, index < checked.snapshot.groupCount →
      ∃ rows, groups[index]? = some rows ∧ GroupWire checked limits index rows := by
    intro index bound
    have groupBound : index < groups.length := by simpa [groupCount] using bound
    let rows := groups.get ⟨index, groupBound⟩
    have decoded : checked.readGroup limits index = .ok rows :=
      by simpa [rows] using paired.get (by simpa using bound) groupBound
    exact ⟨rows, by simp [rows, groupBound], readGroup_wire decoded⟩
  exact ⟨source, int32, byteArray, checked, groups, openedPlain, opened,
    allLeaves, orderedBindings, read, groupCount, groupWire⟩

theorem valid_of_complete_read
    {limits : Limits} {source : Silmaril.Formats.Bytes} {int32 byteArray : Field}
    {checked : Checked int32 byteArray} {groups : List (List Row)}
    (openedPlain : openFile limits source int32 byteArray = .ok checked)
    (opened : openFileOrdered limits source int32 byteArray = .ok checked)
    (allLeaves : checked.snapshot.metadata.schema.length = 3)
    (orderedBindings : checked.int32Binding.columnOrdinal = 0 ∧
      checked.byteArrayBinding.columnOrdinal = 1)
    (read : (List.range checked.snapshot.groupCount).mapM
      (checked.readGroup limits) = .ok groups) :
    valid source (observation int32 byteArray groups) := by
  refine ⟨limits, derivation_of_complete_read openedPlain opened allLeaves orderedBindings read, rfl, ?_⟩
  rfl

theorem valid_of_readFileOrdered_of_schema
    {limits : Limits} {source : Silmaril.Formats.Bytes} {int32 byteArray : Field}
    {table : Scan.Observation String Value}
    (allLeaves : ∀ checked, openFileOrdered limits source int32 byteArray = .ok checked →
      checked.snapshot.metadata.schema.length = 3)
    (read : readFileOrdered limits source int32 byteArray = .ok table) :
    valid source table := by
  unfold readFileOrdered at read
  cases opened : openFileOrdered limits source int32 byteArray with
  | error reason => simp [opened] at read
  | ok checked =>
    cases groupsRead : (List.range checked.snapshot.groupCount).mapM
        (checked.readGroup limits) with
    | error reason => simp [opened, groupsRead] at read
    | ok groups =>
      have tableEq : table = observation int32 byteArray groups := by
        simp [opened, groupsRead] at read
        exact read.symm
      subst table
      exact valid_of_complete_read (openFileOrdered_opened opened)
        opened (allLeaves checked opened) (openFileOrdered_bindings opened) groupsRead

theorem derivation_schema_order {limits : Limits} {derivation : Derivation limits} :
    derivation.checked.int32Binding.columnOrdinal = 0 ∧
      derivation.checked.byteArrayBinding.columnOrdinal = 1 :=
  derivation.orderedBindings

theorem swapped_schema_control {limits : Limits} {derivation : Derivation limits}
    (swapped : derivation.checked.int32Binding.columnOrdinal = 1) : False := by
  have impossible : (0 : Nat) = 1 := derivation.orderedBindings.1.symm.trans swapped
  exact Nat.noConfusion impossible

theorem openFileOrdered_rejects_int32_position {limits : Limits} {source : Silmaril.Formats.Bytes}
    {int32 byteArray : Field} {checked : Checked int32 byteArray}
    (opened : openFile limits source int32 byteArray = .ok checked)
    (position : checked.int32Binding.columnOrdinal = 1) :
    openFileOrdered limits source int32 byteArray =
      .error (.inr (.int32Position 1)) := by
  simp [openFileOrdered, opened, position]

theorem openFileOrdered_rejects_byteArray_position {limits : Limits} {source : Silmaril.Formats.Bytes}
    {int32 byteArray : Field} {checked : Checked int32 byteArray}
    (opened : openFile limits source int32 byteArray = .ok checked)
    (int32Position : checked.int32Binding.columnOrdinal = 0)
    (position : checked.byteArrayBinding.columnOrdinal = 0) :
    openFileOrdered limits source int32 byteArray =
      .error (.inr (.byteArrayPosition 0)) := by
  simp [openFileOrdered, opened, int32Position, position]

theorem flatPlain_le_universal : valid ≤ (FormatRelation.universal) :=
  FormatRelation.le_universal valid

theorem profile_mono {left right : Set Feature} (h : left ⊆ right) :
    profile left ≤ profile right :=
  FormatRelation.restricted_mono h

theorem exactProfile_required : ∀ bytes table, requiredFeatures bytes table ⊆ exactProfile := by
  intro bytes table feature hfeature
  simpa [requiredFeatures, exactProfile] using hfeature

theorem valid_profile_exact : valid ≤ profile exactProfile := by
  intro bytes table validBytes
  exact ⟨validBytes, exactProfile_required bytes table⟩

theorem profile_join_le (left right : Set Feature) :
    profile left ⊔ profile right ≤ profile (left ∪ right) := by
  exact FormatRelation.restricted_sup_le Feature valid requiredFeatures left right

end Silmaril.Formats.Parquet.WholeFile
