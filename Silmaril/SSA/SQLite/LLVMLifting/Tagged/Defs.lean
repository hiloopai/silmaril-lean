module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Defs
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Examples
public import Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms

/-! # Nominal interfaces for the pinned SQLite LLVM definitions

Opaque LLVM pointers carry no pointee tag. The interfaces below record
the C prototypes and required views separately from the Clang spelling.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Tagged

open SQLite.CallsABI

def foreignMutex (c : Mutex) : Nominal.Decl :=
  { Nominal.Examples.lock with target := .foreign c.symbol }

/-- The four unguarded getters. Unknown names have no valid pointee. -/
def getterTag (name : String) : String :=
  if name = "sqlite3_backup_remaining" ∨ name = "sqlite3_backup_pagecount" then "sqlite3_backup"
  else if name = "sqlite3_vtab_distinct" then "sqlite3_index_info"
  else if name = "pcache1Pagecount" then "sqlite3_pcache"
  else ""

def prototype (name : String) : Body → Nominal.Sig
  | .constant .. => ⟨[], some .i32⟩
  | .roundup => ⟨[.i32], some .i32⟩
  | .read .. => ⟨[.ptr (getterTag name)], some .i32⟩
  | .readOrZero .. => ⟨[.ptr "sqlite3_str"], some .i32⟩
  | .clear .second => ⟨[.ptr "sqlite3_file", .ptr "int"], some .i32⟩
  | .clear .fourth => ⟨[.ptr "sqlite3_vfs", .ptr "char", .i32, .ptr "int"], some .i32⟩
  | .copySize => ⟨[.ptr "sqlite3_file", .ptr "sqlite_int64"], some .i32⟩
  | .discard _ => ⟨[.ptr "sqlite3_mutex"], none⟩

/-- Additional allowed sorts for the field, copy and first-member views.
These names do not witness the validity of any cast. -/
def views (name : String) : Body → Nominal.TypeEnv
  | .read .. =>
    if name = "sqlite3_vtab_distinct" then [.ptr "HiddenIndexInfo"]
    else if name = "pcache1Pagecount" then [.ptr "PCache1"] else []
  | .copySize => [.ptr "MemJournal", .i64]
  | .discard _ => [.ptr "pthread_mutex_t", .i32]
  | _ => []

def helpers : Body → List Nominal.Decl
  | .discard c => [foreignMutex c]
  | _ => []

def required (f : Fixture) : Nominal.Body :=
  let sig := prototype f.name f.body
  ⟨(sig.params ++ sig.result.toList ++ views f.name f.body).eraseDups,
    ⟨.local f.name, .sysv64, sig⟩, helpers f.body⟩

/-- Membership binds the proposed form to its canonical C name. Extra
well-formed sorts and uniquely bound callees may be supplied by the client. -/
def Matches (f : Fixture) (b : Nominal.Body) : Prop :=
  (f.name, f.body) ∈ Examples.catalog.map (fun c => (c.name, c.body)) ∧
  b.WF ∧ b.self = (required f).self ∧
  (∀ t ∈ views f.name f.body, t ∈ b.types) ∧
  (∀ d ∈ helpers f.body, d ∈ b.calls)
  deriving Decidable

/-- Check the caller and callee tags before any ABI erasure. The supplied
object spans and per-input guards are checked later. -/
structure Binding (f : Fixture) (text : String) (b : Nominal.Body) : Type where
  original : f.emitted = text
  accepted : Matches f b

def check? (f : Fixture) (text : String) (b : Nominal.Body) : Option (Binding f text b) :=
  if ok : f.emitted = text ∧ Matches f b then some ⟨ok.1, ok.2⟩ else none

theorem prototype_erase (name : String) (body : Body) :
    (prototype name body).erase = body.sig := by
  cases body <;> first | rfl | (rename_i o; cases o <;> rfl)

variable {f : Fixture} {text : String} {b : Nominal.Body}

theorem Binding.signature (r : Binding f text b) : b.self.sig.erase = f.body.sig := by
  rw [r.accepted.2.2.1]
  exact prototype_erase f.name f.body

def Binding.args (r : Binding f text b) (a : b.self.sig.Args) : f.body.sig.Args :=
  cast (congrArg Sig.Args r.signature) (Nominal.eraseArgs b.self.sig.params a)

def Binding.site (r : Binding f text b) (c : Mutex) (shape : f.body = .discard c) :
    Nominal.Site b :=
  ⟨foreignMutex c, r.accepted.2.1, r.accepted.2.2.2.2 _ (by simp [shape, helpers])⟩

/-- The resulting rewrite carries the original LLVM spelling and guard proofs. -/
def Binding.rewrite? (r : Binding f text b) (src dst : SimpleProfiles.Span) (a : b.self.sig.Args) :
    Option (Rewrite f text b.eraseEnv src dst (r.args a)) :=
  f.validate? text b.eraseEnv src dst (r.args a)

def Binding.compile? (_ : Binding f text b) : Option (Program f.body b.eraseEnv) :=
  f.body.compile? b.eraseEnv

end Silmaril.SSA.SQLite.LLVMLifting.Tagged
