module

public import Silmaril.Formats.Feather.V1.FlatBuffers.Defs
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffers

public section

/-! Each V1 FlatBuffers reading step succeeds exactly when its declarative
witness from `FlatBuffers/Defs.lean` holds. The scalar steps assume the table's
inline object lies inside the buffer, as `TableAt` guarantees. -/

namespace Silmaril.Formats.Feather.V1.FlatBuffers

open Silmaril

theorem target_ok_iff (bytes : KBytes) (position result : Nat) :
    target bytes position = .ok result ↔ UOffset bytes position result :=
  Proofs.Formats.Feather.V1.FlatBuffers.target_ok_iff bytes position result

theorem readFBTable_ok_iff (bytes : KBytes) (start : Nat) (table : FBTable) :
    readFBTable bytes start = .ok table ↔ table.start = start ∧ TableAt bytes table :=
  Proofs.Formats.Feather.V1.FlatBuffers.readFBTable_ok_iff bytes start table

theorem slot_ok_iff (bytes : KBytes) (table : FBTable) (index width : Nat)
    (result : Option Nat) :
    slot bytes table index width = .ok result ↔ SlotAt bytes table index width result :=
  Proofs.Formats.Feather.V1.FlatBuffers.slot_ok_iff bytes table index width result

theorem scalar_ok_iff (bytes : KBytes) (table : FBTable) (index width value : Nat)
    (hStop : table.stop ≤ bytes.len) :
    scalar bytes table index width = .ok value ↔ ScalarField bytes table index width value :=
  Proofs.Formats.Feather.V1.FlatBuffers.scalar_ok_iff bytes table index width value hStop

theorem signedScalar_ok_iff (bytes : KBytes) (table : FBTable) (index width value : Nat)
    (hStop : table.stop ≤ bytes.len) :
    signedScalar bytes table index width = .ok value ↔
      NonnegativeField bytes table index width value :=
  Proofs.Formats.Feather.V1.FlatBuffers.signedScalar_ok_iff bytes table index width value hStop

theorem absent_ok_iff (bytes : KBytes) (table : FBTable) (index : Nat) :
    absent bytes table index = .ok () ↔ FieldAbsent bytes table index :=
  Proofs.Formats.Feather.V1.FlatBuffers.absent_ok_iff bytes table index

theorem reference_ok_iff (bytes : KBytes) (table : FBTable) (index : Nat)
    (result : Option Nat) :
    reference bytes table index = .ok result ↔ RefField bytes table index result :=
  Proofs.Formats.Feather.V1.FlatBuffers.reference_ok_iff bytes table index result

theorem stringAt_ok_iff (bytes : KBytes) (position : Nat) (value : String) :
    stringAt bytes position = .ok value ↔ StringAt bytes position value :=
  Proofs.Formats.Feather.V1.FlatBuffers.stringAt_ok_iff bytes position value

theorem optionalString_ok_iff (bytes : KBytes) (table : FBTable) (index : Nat)
    (value : String) :
    optionalString bytes table index = .ok value ↔ StringField bytes table index value :=
  Proofs.Formats.Feather.V1.FlatBuffers.optionalString_ok_iff bytes table index value

theorem vector_ok_iff (bytes : KBytes) (table : FBTable) (index stride first count : Nat) :
    vector bytes table index stride = .ok (first, count) ↔
      VectorField bytes table index stride first count :=
  Proofs.Formats.Feather.V1.FlatBuffers.vector_ok_iff bytes table index stride first count

/-- A non-negative signed field is exactly a stored word below the sign bit. -/
theorem signedValue_eq_self_iff {width value : Nat} :
    signedValue width value = value ↔ value < 2 ^ (8 * width - 1) :=
  Proofs.Formats.Feather.V1.FlatBuffers.signedValue_eq_self_iff

end Silmaril.Formats.Feather.V1.FlatBuffers
