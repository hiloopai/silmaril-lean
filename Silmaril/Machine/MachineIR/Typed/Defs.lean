module

public import Silmaril.Machine.MachineIR.Profiles.Imports
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Examples

/-! Reconstruct nominal arguments only at four checked SQLite boundaries.
Layouts describe the inspected fields. Other members can remain opaque. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Typed
open Silmaril.SSA.SQLite.CallsABI
open Silmaril.X86 (Word Reg)

inductive Leaf where
  | version | length | size | enter
  deriving DecidableEq, Repr

/-- Minimal sort and call requirements of the four lifted bodies. A
caller can supply additional well-formed types and allowed declarations. -/
def Leaf.required : Leaf → Nominal.Body
  | .version => ⟨[.i32], ⟨.local "sqlite3_libversion_number", .sysv64, ⟨[], some .i32⟩⟩, []⟩
  | .length => ⟨[.ptr "sqlite3_str", .i32],
      ⟨.local "sqlite3_str_length", .sysv64, ⟨[.ptr "sqlite3_str"], some .i32⟩⟩, []⟩
  | .size => ⟨[.ptr "sqlite3_file", .ptr "sqlite3_int64", .ptr "MemJournal", .ptr "FilePoint", .i64, .i32],
      ⟨.local "memjrnlFileSize", .sysv64, ⟨[.ptr "sqlite3_file", .ptr "sqlite3_int64"], some .i32⟩⟩, []⟩
  | .enter => Nominal.Examples.enter

def str : Nominal.Record :=
  ⟨"sqlite3_str", ⟨32, 8⟩, [⟨"nChar", 24, .scalar .i32⟩]⟩

def file : Nominal.Record := ⟨"sqlite3_file", ⟨8, 8⟩, []⟩

def journal : Nominal.Record :=
  { Nominal.Examples.journal with fields := [⟨"endpoint", 24, .embedded "FilePoint"⟩] }

def point : Nominal.Record := ⟨"FilePoint", ⟨16, 8⟩, [⟨"iOffset", 0, .scalar .i64⟩]⟩

def Leaf.layouts : Leaf → Nominal.LayoutEnv
  | .version => []
  | .length => [str]
  | .size => [file, journal, point]
  | .enter => [Nominal.Examples.sqliteMutexLayout, Nominal.Examples.mutexLayout]

/-- Compare before erasure, including local-only sorts, target kind, ABI,
nominal prototypes, field identities, alignment and byte offsets. -/
def Fits (f : Leaf) (b : Nominal.Body) (ls : Nominal.LayoutEnv) : Prop :=
  b.WF ∧ b.self = f.required.self ∧
  (∀ t ∈ f.required.types, t ∈ b.types) ∧ (∀ d ∈ f.required.calls, d ∈ b.calls) ∧
  Nominal.layoutsOK b.types ls = true ∧
  (f = .size → "sqlite3_int64" ∉ ls.map Nominal.Record.name) ∧
  ∀ r ∈ f.layouts, ∃ actual ∈ ls, actual.name = r.name ∧ actual.extent = r.extent ∧
    ∀ field ∈ r.fields, field ∈ actual.fields
  deriving Decidable

/-- Machine registers do not identify the live allocation or its dynamic
type. The caller supplies these facts for this invocation. Identities
must distinguish successive allocations at the same machine address. -/
structure Objects where
  space : Reg → Nat
  origin : Reg → Option (Nominal.Location Nat)
  live : Nat → Option Nominal.Block
  view : Nominal.Location Nat → String → Bool
  asJournal : Nominal.Location Nat → Bool
  read : Nominal.Location Nat → Nat → Bool
  write : Nominal.Location Nat → Nat → Bool

/-- Recover a non-null pointer in the ordinary process address space.
The supplied identity, offset, extent and register value must agree. -/
def object? (s : State) (o : Objects) (reg : Reg) (tag : String) (extent : Nominal.Extent) :
    Option (Nominal.Location Nat × Nominal.Block) := do
  let x ← o.origin reg
  let block ← o.live x.allocation
  letI : Decidable (x.within o.live block extent) := by unfold Nominal.Location.within; infer_instance
  guard (o.space reg == 0 && o.view x tag && decide extent.valid &&
    decide (x.within o.live block extent) && x.address block == (s.cpu.core.read reg).toNat)
  return (x, block)

/-- Source-level view and access obligations, in addition to the raw
machine mapping and the shared profile's grants. A null pointer needs
no live object. Coincident addresses alone cannot authorize the cast. -/
def access (f : Leaf) (s : State) (o : Objects) : Bool :=
  match f with
  | .version => true
  | .length =>
    if s.cpu.core.read .rdi = 0 then o.space .rdi == 0 && (o.origin .rdi).isNone else
      (object? s o .rdi str.name str.extent).any fun (x, _) => o.read (x.member 24) 4
  | .size =>
    (object? s o .rdi journal.name journal.extent).any fun (x, _) =>
      o.view x file.name && o.asJournal x && o.read (x.member 24) 8 &&
        (object? s o .rsi "sqlite3_int64" ⟨8, 8⟩).any fun (y, _) => o.write y 8
  | .enter =>
    (object? s o .rdi "sqlite3_mutex" Nominal.Examples.sqliteMutexLayout.extent).any fun (x, _) =>
      o.view (x.member 0) "pthread_mutex_t" && o.read (x.member 0) 40 && o.write (x.member 0) 40

/-- Only an admitted invocation gets nominal values. The object map is
an index and survives erasure unchanged. -/
structure Entry (f : Leaf) (b : Nominal.Body) (ls : Nominal.LayoutEnv) (s : State) (o : Objects) : Type where
  fits : Fits f b ls
  allowed : access f s o = true

def recover? (f : Leaf) (b : Nominal.Body) (ls : Nominal.LayoutEnv) (s : State) (o : Objects) :
    Option (Entry f b ls s o) :=
  if h : Fits f b ls ∧ access f s o = true then some ⟨h.1, h.2⟩ else none

def Entry.args {b ls s o} : (f : Leaf) → Entry f b ls s o → f.required.self.sig.Args
  | .version, _ => ()
  | .length, _ => (⟨s.cpu.core.read .rdi⟩, ())
  | .size, _ => (⟨s.cpu.core.read .rdi⟩, ⟨s.cpu.core.read .rsi⟩, ())
  | .enter, _ => (⟨s.cpu.core.read .rdi⟩, ())

def Entry.lock {b ls s o} (e : Entry .enter b ls s o) : Nominal.Site b :=
  ⟨Nominal.Examples.lock, e.fits.1, e.fits.2.2.2.1 _ (List.Mem.head _)⟩

end Silmaril.Machine.MachineIR.Typed
