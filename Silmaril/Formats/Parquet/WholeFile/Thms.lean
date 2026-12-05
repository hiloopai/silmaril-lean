module

public import Silmaril.Formats.Parquet.WholeFile.Defs
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Thms
import Silmaril.Semantics.Relational.FormatRelation.Thms

/-! Soundness and profile laws for the declarative whole-file clause. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile

open Silmaril.Relational
open Silmaril.Formats.Parquet.Int32ByteArrayGroup


theorem derivation_snapshot {limits : Limits} {derivation : Derivation limits} :
    Snapshot.check (Failure := Unit) limits.snapshot derivation.bytes = .ok derivation.checked.snapshot := by
  exact (openFile_snapshot derivation.opened).1

theorem derivation_group_count {limits : Limits} {derivation : Derivation limits} :
    derivation.groups.length = derivation.checked.snapshot.groupCount :=
  derivation.groupCount

theorem derivation_group_wire {limits : Limits} {derivation : Derivation limits}
    (index : Nat) (bound : index < derivation.checked.snapshot.groupCount) :
    ∃ rows, derivation.groups[index]? = some rows ∧
      GroupWire derivation.checked limits index rows :=
  derivation.groupWire index bound

theorem derivation_of_complete_read
    {limits : Limits} {source : Silmaril.Formats.Bytes} {int32 byteArray : Field}
    {checked : Checked int32 byteArray} {groups : List (List Row)}
    (openedPlain : openFile limits source int32 byteArray = .ok checked)
    (opened : openFileOrdered limits source int32 byteArray = .ok checked)
    (allLeaves : checked.snapshot.metadata.schema.length = 3)
    (orderedBindings : checked.int32Binding.columnOrdinal = 0 ∧
      checked.byteArrayBinding.columnOrdinal = 1)
    (read : (List.range checked.snapshot.groupCount).mapM
      (checked.readGroup limits) = .ok groups)
    (groupCount : groups.length = checked.snapshot.groupCount)
    (groupWire : ∀ index, index < checked.snapshot.groupCount →
      ∃ rows, groups[index]? = some rows ∧ GroupWire checked limits index rows) :
    ∃ derivation : Derivation limits,
      derivation.bytes = source ∧ derivation.groups = groups := by
  exact ⟨⟨source, int32, byteArray, checked, groups, openedPlain, opened,
    allLeaves, orderedBindings, read, groupCount, groupWire⟩, rfl, rfl⟩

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
