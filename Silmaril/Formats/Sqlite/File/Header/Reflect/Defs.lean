module

public import Silmaril.Formats.Sqlite.File.Header.Fields.Defs
public import Silmaril.Prelude.ByteStruct.Array.Defs
public import Silmaril.Prelude.CReflect.Typed

/-! # Reflection of the SQLite file header

Members are exact byte slots. Numeric interpretation, including page-size
sentinels, remains with the existing big-endian reader.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

namespace Field

def label : Field → String
  | .magic => "magic"
  | .pageSize => "pageSize"
  | .writeVersion => "writeVersion"
  | .readVersion => "readVersion"
  | .reserved => "reserved"
  | .maxPayload => "maxPayload"
  | .minPayload => "minPayload"
  | .leafPayload => "leafPayload"
  | .changeCounter => "changeCounter"
  | .pageCount => "pageCount"
  | .freelistTrunk => "freelistTrunk"
  | .freelistCount => "freelistCount"
  | .schemaCookie => "schemaCookie"
  | .schemaFormat => "schemaFormat"
  | .cacheSize => "cacheSize"
  | .largestRoot => "largestRoot"
  | .encoding => "encoding"
  | .userVersion => "userVersion"
  | .incrementalVacuum => "incrementalVacuum"
  | .applicationId => "applicationId"
  | .expansion => "expansion"
  | .versionValidFor => "versionValidFor"
  | .sqliteVersion => "sqliteVersion"

def position (f : Field) : Fin 23 := ⟨f.ctorIdx, by cases f <;> decide⟩

def atPosition (i : Fin 23) : Field := all.get i

abbrev slots : CReflect.Slots where
  count := 23
  Index := Field
  toFin := position
  fromFin := atPosition
  from_to f := by cases f <;> rfl
  to_from := by decide +kernel
  name := label
  type := fun f => Vector UInt8 f.width

/-- Each file field is an array of octets, including the numeric fields. -/
def record : CLayout.Record ScalarABI.CScalar 23 where
  members i := CLayout.HasType.ty (Vector UInt8 (atPosition i).width)

end Field

instance : CReflect.StructLike Raw := ⟨Field.slots⟩
instance : CReflect.StructLike Validated := ⟨Field.slots⟩
instance : CLayout.HasType Raw := ⟨Field.record.ty⟩
instance : CLayout.HasType Validated := ⟨Field.record.ty⟩

/-- A validated header retains the same wire bytes, even for normalized values. -/
def Validated.slot (h : Validated) (f : Field) : Field.slots.type f := h.raw.slot f

open ScalarABI (CScalar Target)

abbrev Field.group (abi : Target) :
    CReflect.Group .struct slots (LayoutTree.resolve abi record.ty) where
  packed := false
  members i := LayoutTree.resolve abi (record.members i)
  eq := rfl
  names _ := trivial

instance (abi : Target) : CReflect.HasBindingIn abi Raw CScalar :=
  ⟨.record (Field.group abi)⟩

instance : CReflect.HasBinding Raw CScalar :=
  CReflect.HasBindingIn.select Target.x86_64SysV Raw rfl

instance (abi : Target) : CReflect.HasBindingIn abi Validated CScalar :=
  ⟨.record (Field.group abi)⟩

instance : CReflect.HasBinding Validated CScalar :=
  CReflect.HasBindingIn.select Target.x86_64SysV Validated rfl

def Field.providers (abi : Target) :
    CReflect.FieldProviders (.explicit abi) CScalar slots := fun _ => .explicit abi

instance (abi : Target) : CReflect.CTypeLikeIn abi Raw CScalar where
  providers := Field.providers abi
  agrees := ⟨rfl, by intro f; cases f <;> rfl⟩

instance : CReflect.CTypeLike Raw CScalar :=
  CReflect.CTypeLikeIn.select Target.x86_64SysV Raw rfl

instance (abi : Target) : CReflect.CTypeLikeIn abi Validated CScalar where
  providers := Field.providers abi
  agrees := ⟨rfl, by intro f; cases f <;> rfl⟩

instance : CReflect.CTypeLike Validated CScalar :=
  CReflect.CTypeLikeIn.select Target.x86_64SysV Validated rfl

end Silmaril.Formats.Sqlite.File.Header.Raw
