module

import Silmaril.Formats.Sqlite.ExtensionABI.Reflection.Thms
meta import Silmaril.Formats.Sqlite.ExtensionABI.Reflection.Defs

namespace Silmaril.SqliteABI.ExtensionABI

open CReflect SqliteABI.Reflection

variable {A : Type} (abi : A) [ABI.Aligned abi Atom]

example (t : Table) : PointerMeta.Full (Object t) Atom := inferInstance
example (t : Table) : PointerMeta.FullIn abi (Object t) Atom := inferInstance
example (s : Slot) : PointerDecl.nullable? (Object s) = none := rfl
example : PointerDecl.target? Stable.sqlite3_loadext_entry = some (FunctionType Stable.loadext.cType) := rfl
example : shapeOf V35300.sqlite3_api_routines = shapeOf V35304.sqlite3_api_routines := rfl
example : bindingIn abi V35300.sqlite3_api_routines = bindingIn abi V35304.sqlite3_api_routines := rfl
example (t : Table) :
    (StructLike.fields (Object t)).count = t.slots.length := rfl
example (t : Table) (i : Fin t.slots.length) :
    (StructLike.fields (Object t)).type i = Object (t.slot i).signature.atom := rfl

-- The extension table and the incomplete sqlite3.h tag are distinct declarations.
#check_failure shapeOf (Object Handle.apiRoutines)
#check_failure Pointer.width Stable.sqlite3_loadext_entry

-- Exercise the versioned provider, including absence at each earlier boundary.
#guard ((membersOf Table.v35004).index? "db_status64").isNone
#guard ((membersOf Table.v35103).index? "str_truncate").isNone
#guard ((membersOf Table.v35304).index? "incomplete").isNone
#guard ((membersOf Table.v35401).index? "incomplete").map Fin.val == some 277
#guard ((membersOf Table.v35401).field? "result_str").bind Field.pointee? ==
    some (.function "void (*)(sqlite3_context *, sqlite3_str *, int)")

end Silmaril.SqliteABI.ExtensionABI
