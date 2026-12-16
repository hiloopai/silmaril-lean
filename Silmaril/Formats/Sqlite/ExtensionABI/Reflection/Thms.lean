module

public import Silmaril.Formats.Sqlite.ExtensionABI.Reflection.Defs
public import Silmaril.Formats.Sqlite.ABI.Reflection.Fields.Thms

/-! All extension slots retain their declared function pointer types. -/

public section
namespace Silmaril.SqliteABI.ExtensionABI

open SqliteABI.Reflection

variable (t : Table) (i : Fin t.slots.length)

theorem Table.member_type :
    (t.members.field i).type = Object (Atom.callback (t.slot i).signature.cType) := rfl

theorem Table.member_target :
    (t.members.field i).pointee? = some (.function (t.slot i).signature.cType) := rfl

theorem Table.member_direct : (t.members.field i).pointers.info = .direct := rfl

theorem Table.reflected_placement {A : Type} (abi : A) [ABI.Aligned abi Atom] :
    (group t (ABI.field abi)).placement = t.layout abi := rfl

end Silmaril.SqliteABI.ExtensionABI
