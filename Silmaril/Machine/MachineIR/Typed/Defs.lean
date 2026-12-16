module

public import Silmaril.Machine.MachineIR.Profiles.Imports
public import Silmaril.SSA.SimpleProfiles.Nominal.SQLite

/-! Reconstruct nominal arguments only at four checked SQLite boundaries.
Layouts describe the inspected fields. Other members can remain opaque. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Typed
open Silmaril.SSA.SQLite.CallsABI
open Silmaril.X86 (Word Reg)
open Silmaril.SSA.SimpleProfiles.Nominal (Origin nChar endpoint sizeOut mutex fileSize)

inductive Leaf where
  | version | length | size | enter
  deriving DecidableEq, Repr

/-- Sort and call requirements of the four lifted bodies. A
caller can supply additional well-formed types and allowed declarations. -/
def Leaf.required : Leaf → Nominal.Body
  | .version => Silmaril.SSA.SimpleProfiles.Nominal.version.spec
  | .length => Silmaril.SSA.SimpleProfiles.Nominal.length.spec
  | .size =>
    -- The shared SSA program begins after the source's downcast.
    { fileSize.spec with
      types := .ptr "sqlite3_file" :: .ptr "FilePoint" :: .ptr "sqlite3_int64" :: fileSize.spec.types
      self := { fileSize.spec.self with sig := ⟨[.ptr "sqlite3_file", .ptr "sqlite_int64"], some .i32⟩ } }
  | .enter => Nominal.Examples.enter

def file : Nominal.Record := ⟨"sqlite3_file", ⟨8, 8⟩, []⟩

def Leaf.layouts : Leaf → Nominal.LayoutEnv
  | .version => []
  | .length => Silmaril.SSA.SimpleProfiles.Nominal.length.records
  | .size => file :: fileSize.records
  | .enter => Silmaril.SSA.SimpleProfiles.Nominal.enter.records

/-- Compare before erasure, including local-only sorts, target kind, ABI,
nominal prototypes, field identities, alignment and byte offsets. -/
def Fits (f : Leaf) (b : Nominal.Body) (ls : Nominal.LayoutEnv) : Prop :=
  b.WF ∧ b.self = f.required.self ∧
  (∀ t ∈ f.required.types, t ∈ b.types) ∧ (∀ d ∈ f.required.calls, d ∈ b.calls) ∧
  Nominal.layoutsOK b.types ls = true ∧
  (f = .size → "sqlite_int64" ∉ ls.map Nominal.Record.name ∧
    "sqlite3_int64" ∉ ls.map Nominal.Record.name) ∧
  ∀ r ∈ f.layouts, ∃ actual ∈ ls, actual.name = r.name ∧ actual.extent = r.extent ∧
    ∀ field ∈ r.fields, field ∈ actual.fields
  deriving Decidable

/-- Machine registers do not identify the live allocation or its dynamic
type. The caller supplies these facts for this invocation. Identities
must distinguish successive allocations at the same machine address. -/
structure Objects where
  os : Silmaril.SSA.SimpleProfiles.Nominal.Objects
  space : Reg → Nat
  origin : Reg → Option (Nat × Nat)
  asJournal : Nominal.Location Nat → Bool
  read : Nominal.Location Nat → Nat → Bool
  write : Nominal.Location Nat → Nat → Bool

/-- Bind the reconstructed object to independent identity and offset
evidence for the register. Never choose an allocation just by address. -/
def bound (s : State) (o : Objects) (r : Reg) (tag : String) (allow : Origin → Bool) : Bool :=
  (o.os.origin tag (s.cpu.core.read r)).any fun x =>
    o.space r == 0 && o.origin r == some (x.loc.allocation, x.loc.offset) && allow x

/-- The public header and dynamic journal must refer to the same block
at the same offset. Permission for the dynamic cast is a separate check. -/
def header (o : Objects) (p : Word) (x : Origin) : Bool :=
  (o.os.origin file.name p).any fun f =>
    f.tag == file.name && f.space == 0 && decide (file.extent.size ≤ f.capacity) && f.block == x.block &&
      f.loc.allocation == x.loc.allocation && f.loc.offset == x.loc.offset

/-- Aliases in one live allocation are allowed. Distinct allocations
in the same address space must have disjoint byte ranges. -/
def Compatible (x y : Origin) : Prop :=
  if x.loc.allocation = y.loc.allocation then x.block = y.block else
    x.block.base + x.block.size ≤ y.block.base ∨ y.block.base + y.block.size ≤ x.block.base
  deriving Decidable

/-- Source-level view and access obligations, in addition to the raw
machine mapping and shared byte grants. All non-null objects use the
nominal profile's checked origins, bounds and alignments. -/
def access (f : Leaf) (s : State) (o : Objects) : Bool :=
  let p := s.cpu.core.read .rdi
  let q := s.cpu.core.read .rsi
  match f with
  | .version => true
  | .length =>
    if p = 0 then o.space .rdi == 0 && (o.origin .rdi).isNone else
      nChar.live o.os p && bound s o .rdi nChar.ptr.tag (fun x => o.read (x.loc.member 24) 4)
  | .size =>
    (endpoint.live o.os p && sizeOut.live o.os q) &&
      bound s o .rdi endpoint.ptr.tag (fun x =>
        (header o p x && o.asJournal x.loc && o.read (x.loc.member 24) 8) &&
        bound s o .rsi sizeOut.ptr.tag (fun y => o.write y.loc 8 && decide (Compatible x y)))
  | .enter =>
    mutex.live o.os p && bound s o .rdi mutex.parent.tag (fun x =>
      o.read (x.loc.member 0) 40 && o.write (x.loc.member 0) 40)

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

/-- Supply the argument of the SSA body only after the checked downcast. -/
def Entry.journalArgs {b ls s o} (_ : Entry .size b ls s o) : fileSize.spec.self.sig.Args :=
  (⟨s.cpu.core.read .rdi⟩, ⟨s.cpu.core.read .rsi⟩, ())

def Entry.lock {b ls s o} (e : Entry .enter b ls s o) : Nominal.Site b :=
  ⟨Nominal.Examples.lock, e.fits.1, e.fits.2.2.2.1 _ (List.Mem.head _)⟩

end Silmaril.Machine.MachineIR.Typed
