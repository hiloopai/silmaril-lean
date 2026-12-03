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

theorem valid_is_unrestricted_relation : valid ≤ (FormatRelation.universal) :=
  FormatRelation.le_universal valid

theorem profile_mono {left right : Set Feature} (h : left ⊆ right) :
    profile left ≤ profile right :=
  FormatRelation.restricted_mono h

theorem exactProfile_used : ∀ bytes table, used bytes table ⊆ exactProfile := by
  intro bytes table feature hfeature
  simpa [used, exactProfile] using hfeature

theorem valid_profile_exact : valid ≤ profile exactProfile := by
  intro bytes table validBytes
  exact ⟨validBytes, exactProfile_used bytes table⟩

theorem profile_join_le (left right : Set Feature) :
    profile left ⊔ profile right ≤ profile (left ∪ right) := by
  exact FormatRelation.restricted_sup_le Feature valid used left right

end Silmaril.Formats.Parquet.WholeFile
