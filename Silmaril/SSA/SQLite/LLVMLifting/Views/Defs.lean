module

public import Silmaril.SSA.SQLite.LLVMLifting.Tagged.Thms
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Syntax
public import Silmaril.SSA.SimpleProfiles.Nominal.SQLite

/-! # Per-definition LLVM types in the typed and void-pointer views

Register numbers come from the checked Clang templates. Pointee names
and partial record descriptions are separate, checked C annotations.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Views

open SQLite.CallsABI.Nominal (View LocalTy Dialect Record LayoutEnv)

def backup : Record :=
  ⟨"sqlite3_backup", ⟨80, 8⟩, [⟨"nRemaining", 60, .scalar .i32⟩, ⟨"nPagecount", 64, .scalar .i32⟩]⟩

def cache : Record := ⟨"PCache1", ⟨88, 8⟩, [⟨"nPage", 56, .scalar .i32⟩]⟩

def info : Record := ⟨"sqlite3_index_info", ⟨96, 8⟩, []⟩

def hidden : Record := ⟨"HiddenIndexInfo", ⟨32, 8⟩, [⟨"eDistinct", 16, .scalar .i32⟩]⟩

/-- The hidden object follows the public header in the same allocation. -/
def records (f : Fixture) : LayoutEnv :=
  match f.body with
  | .readOrZero _ => SimpleProfiles.Nominal.length.records
  | .read .. =>
    if f.name = "sqlite3_vtab_distinct" then [info, hidden]
    else if f.name = "pcache1Pagecount" then [cache] else [backup]
  | .copySize => SimpleProfiles.Nominal.fileSize.records
  | .discard _ => SimpleProfiles.Nominal.enter.records
  | _ => []

def fieldTag (name : String) : String :=
  if name = "sqlite3_vtab_distinct" then "int"
  else if name = "pcache1Pagecount" then "unsigned int" else "Pgno"

/-- Every instruction with a result, in textual order. Basic block labels
share LLVM's numbering space but are not data registers. -/
def registers (f : Fixture) : List (Nat × LocalTy) :=
  match f.body with
  | .constant .. | .clear _ => []
  | .roundup => [(2, .atom .i32), (3, .atom .i32)]
  | .read .. => [(2, .atom (.ptr (fieldTag f.name))), (3, .atom .i32)]
  | .readOrZero _ =>
    [(2, .i1), (4, .atom (.ptr "u32")), (5, .atom .i32), (7, .atom .i32)]
  | .copySize => [(3, .atom (.ptr "sqlite3_int64")), (4, .atom .i64)]
  | .discard _ => [(2, .atom .i32)]

/-- GEP element and index sorts, plus storage types used by the
selected record descriptions even if no register has that sort. -/
def extra : Body → CallsABI.Nominal.TypeEnv
  | .read .. | .readOrZero _ => [.i8, .i64]
  | .copySize => [.i8, .i64, .ptr "FilePoint", .ptr "FileChunk"]
  | _ => []

def locals (f : Fixture) : List LocalTy :=
  (registers f).map Prod.snd ++ ((Tagged.required f).types ++ extra f.body).map .atom ++
    (records f).map (fun r => .record r.name)

def project : View → LocalTy → LocalTy
  | .typed, t => t
  | .voidPtr, t => t.voidPtr

/-- Minimal dialect for the selected layouts and the complete LLVM body. -/
def required (f : Fixture) : Dialect :=
  let types := (locals f).filterMap fun t => match t with | .atom a => some a | _ => none
  ⟨{ Tagged.required f with types := types.eraseDups }, records f, decide (.i1 ∈ locals f)⟩

/-- Additional fields are allowed, subject to layout well-formedness.
Every selected member must retain its storage type and offset. -/
def Describes (d : Dialect) (r : Record) : Prop :=
  ∃ actual ∈ d.layouts, actual.name = r.name ∧ actual.extent = r.extent ∧
    ∀ field ∈ r.fields, field ∈ actual.fields
  deriving Decidable

def Covers (f : Fixture) (d : Dialect) : Prop :=
  d.WF ∧ (∀ t ∈ locals f, d.allows .typed t = true) ∧
    ∀ r ∈ records f, Describes d r
  deriving Decidable

/-- The original metadata must pass even when only the void view is
requested. A visible table alone does not determine that metadata. -/
structure Binding (f : Fixture) (text : String) (d : Dialect) where
  source : Tagged.Binding f text d.body
  covers : Covers f d

def check? (f : Fixture) (text : String) (d : Dialect) : Option (Binding f text d) :=
  if ok : Covers f d then
    (Tagged.check? f text d.body).map fun r => ⟨r, ok⟩
  else none

variable {f : Fixture} {text : String} {d : Dialect}

theorem Binding.allows (r : Binding f text d) (v : View) (t : LocalTy) (h : t ∈ locals f) :
    d.allows v (project v t) = true := by
  cases v
  · exact r.covers.2.1 t h
  · exact CallsABI.Nominal.void_local (r.covers.2.1 t h)

/-- Return a sort indexed by the particular body for a named SSA result. -/
def Binding.register (r : Binding f text d) (v : View) {n : Nat} {t : LocalTy}
    (h : (n, t) ∈ registers f) : d.Sort v :=
  ⟨project v t, r.allows v t (by
    simp only [locals, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)))⟩

theorem interface (d : Dialect) (v : View) :
    (v.body d.body).self.erase = d.body.self.erase ∧ (v.body d.body).eraseEnv = d.body.eraseEnv := by
  cases v
  · exact ⟨rfl, rfl⟩
  · exact ⟨CallsABI.Nominal.void_decl _, CallsABI.Nominal.void_env _⟩

theorem Binding.signature (r : Binding f text d) (v : View) :
    (v.body d.body).self.sig.erase = f.body.sig :=
  (congrArg CallsABI.Decl.sig (interface d v).1).trans r.source.signature

def Binding.args (r : Binding f text d) (v : View) (a : (v.body d.body).self.sig.Args) :
    f.body.sig.Args :=
  cast (congrArg CallsABI.Sig.Args (r.signature v))
    (CallsABI.Nominal.eraseArgs (v.body d.body).self.sig.params a)

def Binding.compile? (_ : Binding f text d) (v : View) :
    Option (Program f.body (v.body d.body).eraseEnv) :=
  f.body.compile? (v.body d.body).eraseEnv

end Silmaril.SSA.SQLite.LLVMLifting.Views
