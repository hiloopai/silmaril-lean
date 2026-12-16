module

public import Silmaril.Compiler.C.CLifting.Source
public import Silmaril.Compiler.C.CLifting.Copy
public import Silmaril.Compiler.C.CLifting.Wrapper
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Defs
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Examples

/-! Read the fixed SysV prototypes of the selected Ail programs before
erasing a pointer to its ABI bits. Typedefs also name anonymous unions. -/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting.Signatures

open Cerberus SSA.SQLite.CallsABI.Nominal

/-- Require a single named typedef. No fallback to an untyped word. -/
def pointee? : Ctype → Option String
  | .mk ann _ =>
    match ann.filterMap (fun a => match a with
      | .typedef ⟨_, _, .id name⟩ => some name
      | _ => none) with
    | [name] => some name
    | _ => none

def scalar? : Ctype → Option Ty
  | .mk _ (.basic (.integer (.signed .int))) => some .i32
  | .mk _ (.pointer _ t) => (pointee? t).map Ty.ptr
  | _ => none

/-- Only the sole definition and prototyped external declarations are
eligible. Reject variadics, noreturn functions and unsupported scalar types. -/
def declaration? (a : Ail.TypedProgram) (g : Sym) : Option Decl := do
  let [(self, _)] := a.2.functionDefinitions | none
  let [(s, _, _, .function proto ret ps false _ false)] :=
    a.2.declarations.filter (fun d => d.1.number == g.number) | none
  let .id name := s.description | none
  let isSelf := self.number == g.number
  guard (isSelf || proto)
  let params ← ps.mapM (fun p => scalar? p.2.1)
  let result ← match ret.2 with
    | .mk _ .void => some none
    | ty => (scalar? ty).map some
  return ⟨if isSelf then .local name else .foreign name, .sysv64, ⟨params, result⟩⟩

/-- Check the sole definition and the entire ordered list of allowed
callees against the declarations in its extracted context. -/
def Matches (b : Body) (a : Ail.TypedProgram) : Prop :=
  b.WF ∧ declaration? a (entry a) = some b.self ∧
    ((a.2.declarations.filter (fun d => d.1.number != (entry a).number)).mapM
      (fun d => declaration? a d.1)) = some b.calls

def query (q : Query) : Body :=
  ⟨[.i32], ⟨.local q.name, .sysv64, ⟨[], some .i32⟩⟩, []⟩

def length : Body :=
  ⟨[.ptr "sqlite3_str", .i32], ⟨.local "sqlite3_str_length", .sysv64,
    ⟨[.ptr "sqlite3_str"], some .i32⟩⟩, []⟩

/-- The cast target is an intermediate type. The caller passes a file. -/
def size : Body :=
  ⟨[.ptr "sqlite3_file", .ptr "sqlite_int64", .ptr "MemJournal", .i64, .i32],
    ⟨.local "memjrnlFileSize", .sysv64, ⟨[.ptr "sqlite3_file", .ptr "sqlite_int64"], some .i32⟩⟩, []⟩

/-- Check the intermediate sorts at the point where their address bits coincide. -/
def lockTypes {P g} (c : LockWrapper P g) : Prop :=
  pointee? c.objectType = some "sqlite3_mutex" ∧
    ∃ t, Compile.C.typeOf c.address = .ptr t ∧ pointee? t = some "pthread_mutex_t"

def sizeTypes {P g} (c : Copy P g) : Prop :=
  pointee? c.src = some "sqlite3_file" ∧ pointee? c.dst = some "sqlite_int64" ∧
    pointee? c.journal = some "MemJournal" ∧
    ∃ t, Compile.C.typeOf c.init = .ptr t ∧ pointee? t = some "MemJournal"

end Silmaril.Compiler.C.CLifting.Signatures
