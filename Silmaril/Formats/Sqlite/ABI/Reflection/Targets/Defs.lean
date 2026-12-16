module

public import Silmaril.Formats.Sqlite.ABI.Object.Defs

/-! # Symbolic SQLite pointees

The pointer atom keeps the full declarator, including qualifiers. Its target
identifies a declaration without assigning the target a width or a value.
-/

@[expose] public section
namespace Silmaril.SqliteABI

/-- Nominal identities for declarations outside the object catalogue. -/
inductive ForeignType (name : String) : Type
inductive FunctionType (signature : String) : Type

inductive Pointee where
  | opaque (handle : Handle)
  | publicStruct (code : PublicStruct)
  | internalStruct (code : InternalStruct)
  | typedef (code : Alias)
  | atom (code : Atom)
  | foreign (name : String)
  | function (signature : String)
  deriving DecidableEq, Repr

/-- No layout is required for the type behind a pointer. -/
abbrev Pointee.type : Pointee → Type
  | .opaque h => Stable.Opaque h
  | .publicStruct s => Stable.Struct s
  | .internalStruct s => V35401.Struct s
  | .typedef a => Stable.Typedef a
  | .atom a => Object a
  | .foreign name => ForeignType name
  | .function sig => FunctionType sig

/-- Recognized spellings in the five pinned builds. Unknown spellings stay unresolved. -/
def Atom.pointee? : Atom → Option Pointee
  | .callback sig => some (.function sig)
  | .scalar .pointer => some (.foreign "void")
  | .scalar _ => none
  | .ptr s => match s with
    | "sqlite3 *" => some (.opaque .db)
    | "sqlite3_mutex *" => some (.opaque .mutex)
    | "sqlite3_api_routines *" => some (.opaque .apiRoutines)
    | "sqlite3_stmt *" => some (.opaque .stmt)
    | "sqlite3_value *" => some (.opaque .value)
    | "sqlite3_context *" => some (.opaque .context)
    | "sqlite3_blob *" => some (.opaque .blob)
    | "sqlite3_str *" => some (.opaque .str)
    | "sqlite3_pcache *" => some (.opaque .pcache)
    | "sqlite3_backup *" => some (.opaque .backup)
    | "Fts5Context *" => some (.opaque .fts5Context)
    | "Fts5Tokenizer *" => some (.opaque .fts5Tokenizer)
    | "sqlite3_value **" => some (.atom Handle.value.pointer)
    | "const struct sqlite3_io_methods *" => some (.publicStruct .ioMethods)
    | "const sqlite3_module *" => some (.publicStruct .vtabModule)
    | "sqlite3_vfs *" => some (.publicStruct .vfs)
    | "sqlite3_vtab *" => some (.publicStruct .vtab)
    | "struct sqlite3_index_constraint *" => some (.publicStruct .indexConstraint)
    | "struct sqlite3_index_constraint_usage *" => some (.publicStruct .indexConstraintUsage)
    | "struct sqlite3_index_orderby *" => some (.publicStruct .indexOrderby)
    | "sqlite3_rtree_dbl *" => some (.typedef .rtreeDbl)
    | "Mem *" => some (.internalStruct .value)
    | "FuncDef *" => some (.internalStruct .funcDef)
    | "char *" | "const char *" => some (.atom (.scalar .char))
    | "const unsigned char *" | "u8 *" => some (.atom (.scalar .unsignedChar))
    | "unsigned int *" | "u32 *" => some (.atom (.scalar .unsignedInt))
    | "double *" => some (.atom (.scalar .double))
    | "i64 *" => some (.atom (.scalar .longLong))
    | _ =>
      let foreign := ["void", "Btree", "CollSeq", "FuncDestructor", "Index", "KeyInfo",
        "Parse", "SubProgram", "SubrtnSig", "Table", "VTable", "Vdbe", "WhereClause"]
      (foreign.find? (fun name => s == name ++ " *")).map Pointee.foreign

end Silmaril.SqliteABI
