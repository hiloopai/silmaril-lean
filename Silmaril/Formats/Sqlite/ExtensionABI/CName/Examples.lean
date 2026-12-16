module

import Silmaril.Formats.Sqlite.ExtensionABI.CName.Defs

namespace Silmaril.SqliteABI

example (s : PublicStruct) : CName.Agrees (Stable.Struct s) s := inferInstance
example (s : InternalStruct) : CName.Agrees (V35401.Struct s) s := inferInstance
example (u : InternalUnion) : CName.Agrees (V35401.Union u) u := inferInstance
example (h : Handle) : CName.Agrees (Stable.Opaque h) h := inferInstance
example (v : V35103.Variant) : CName.Agrees (Object v) v := inferInstance
example (v : V35300.Variant) : CName.Agrees (Object v) v := inferInstance
example (t : ExtensionABI.Table) : CName.Agrees (Object t) t := inferInstance
example (t : MethodTable) : cNameOf (Object t) = cNameOf t.aggregate := rfl
example (u : InternalUnion) : cNameOf (Object (Member.embedded u)) = cNameOf u := rfl

example : cNameOf (Stable.Struct .indexConstraint) =
    .struct (.named "sqlite3_index_constraint") none := rfl
example : cNameOf (Stable.Struct .file) =
    .struct (.named "sqlite3_file") (some "sqlite3_file") := rfl
example : cNameOf (V35401.Union .funcLinks) = .union .anonymous none := rfl
example : cNameOf (V35401.Union .memValue) = .union (.named "MemValue") none := rfl

-- Matching names coexist with different declarations in the same import.
example : cNameOf V35004.P4 = cNameOf V35304.P4 ∧
    cNameOf V35304.P4 = cNameOf V35401.P4 := ⟨rfl, rfl⟩
example : cNameOf V35103.Backup = cNameOf V35401.Backup := rfl
example : cNameOf V35300.VdbeOp = cNameOf V35401.VdbeOp := rfl
example : V35304.p4Fields.length ≠ InternalUnion.p4.fields.length := by decide +kernel
example (t : ExtensionABI.Table) :
    cNameOf (Object t) = cNameOf (Stable.Opaque .apiRoutines) := rfl
example : partialLayoutOf (Stable.Opaque .apiRoutines) = .error .opaque := rfl

#check_failure layoutOf (Stable.Opaque .apiRoutines)
#check_failure cNameOf (Stable.Pointer .apiRoutines)
#check_failure cNameOf (Stable.Typedef .int64)
#check_failure cNameOf ExtensionABI.Stable.sqlite3_loadext_entry
#check_failure cNameOf (Object (Member.array .char 16))
#check_failure cNameOf (InternalUnion.p4, InternalUnion.memValue)
#check_failure (inferInstance : CName.Agrees V35401.P4 V35300.Variant.p4)

end Silmaril.SqliteABI
