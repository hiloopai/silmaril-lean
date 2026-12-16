module

public import Silmaril.Formats.Sqlite.ABI.Reflection.Fields.Defs
public import Silmaril.Formats.Sqlite.ExtensionABI.Defs

/-! # Typed reflection of the complete, versioned SQLite extension tables -/

@[expose] public section
namespace Silmaril.SqliteABI.ExtensionABI

open SqliteABI.Reflection

instance (s : Slot) : HasPointerInfo (Object s) := ⟨.direct⟩
instance (s : Slot) : PointerDecl (Object s) :=
  ⟨some (FunctionType s.signature.cType), none⟩

/-- Each label belongs to the table. Its child retains the entire callback signature. -/
def Table.members (t : Table) : Members :=
  ⟨t.slots.length, fun i => (t.slot i).name, fun i => .atom (t.slot i).signature.atom⟩

instance (t : Table) : Reflected t :=
  ⟨.struct, Handle.apiRoutines.cName, t.members, fun _ => rfl⟩

instance (t : Table) : CReflect.StructLike (Object t) := ⟨t.members.slots⟩

end Silmaril.SqliteABI.ExtensionABI
