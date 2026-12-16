module

public import Silmaril.Formats.Sqlite.ABI.CName.Defs
public import Silmaril.Formats.Sqlite.ExtensionABI.Defs

@[expose] public section
namespace Silmaril.SqliteABI.ExtensionABI

/-- sqlite3ext.h completes the named struct declared by sqlite3.h. -/
instance (t : Table) : HasCName t := ⟨cNameOf Handle.apiRoutines⟩

end Silmaril.SqliteABI.ExtensionABI
