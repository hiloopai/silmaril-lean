module

public import Silmaril.Prelude.CName.Defs
public import Silmaril.Formats.Sqlite.ABI.Object.Defs

/-! # C declaration names in the five stock SQLite builds -/

@[expose] public section
namespace Silmaril.SqliteABI

/-- The nominal object is indexed by its declaration, even for an opaque tag. -/
instance {K : Type} (x : K) [HasCName x] : HasCName (Object x) := ⟨cNameOf x⟩

instance {K : Type} (x : K) [HasCName x] : CName.Agrees (Object x) x := ⟨rfl⟩

/-- The three nested tags of sqlite3_index_info have no corresponding typedef. -/
def PublicStruct.declName : PublicStruct → CName.Decl
  | .indexConstraint => .struct (.named "sqlite3_index_constraint") none
  | .indexOrderby => .struct (.named "sqlite3_index_orderby") none
  | .indexConstraintUsage => .struct (.named "sqlite3_index_constraint_usage") none
  | s => .struct (.named s.cName) (some s.cName)

instance (s : PublicStruct) : HasCName s := ⟨s.declName⟩
instance (h : Handle) : HasCName h := ⟨.struct (.named h.cName) (some h.cName)⟩

/-- Use the catalogue typedef when there are additional aliases such as Mem and Op. -/
instance (s : InternalStruct) : HasCName s := ⟨.struct (.named s.cName) (some s.cName)⟩

def InternalUnion.declName : InternalUnion → CName.Decl
  | .memValue => .union (.named "MemValue") none
  | .p4 => .union (.named "p4union") none
  | .funcLinks => .union .anonymous none

instance (u : InternalUnion) : HasCName u := ⟨u.declName⟩
instance (u : InternalUnion) : HasCName (Member.embedded u) := ⟨cNameOf u⟩

instance (r : Aggregate) : HasCName r where
  decl := match r with
    | .header s => cNameOf s
    | .internal s => cNameOf s
    | .union u => cNameOf u

instance (t : MethodTable) : HasCName t := ⟨cNameOf t.aggregate⟩

/-- Names persist across these changes to the fields and arms. -/
instance (v : V35300.Variant) : HasCName v := ⟨cNameOf v.current⟩

instance (v : V35103.Variant) : HasCName v where
  decl := match v with
    | .p4 => cNameOf InternalUnion.p4
    | .vdbeOp => cNameOf InternalStruct.vdbeOp

end Silmaril.SqliteABI
