module

public import Silmaril.Dwarf.Names.Links.Defs

/-! # Exact DWARF 5 name coverage against independent compiler or DIE facts -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Inventory
open Index Links

/-- A canonical destination, independent of contribution layout or CU locator. -/
structure Key where
  name : List UInt8
  unit : Info.UnitId
  die : Nat
  tag : Nat
  deriving DecidableEq, Repr

/-- Effective attributes after inheritance. Supply actual opcode numbers from
decoded locations, never raw bytes. Empty lists assert known absence. -/
structure Fact where
  unit : Info.UnitId
  die : Nat
  tag : Nat
  declaration : Bool
  name : Option (List UInt8)
  linkage : Option (List UInt8)
  attrs : List Nat
  locationOps : List Nat
  deriving DecidableEq, Repr

/-- DWARF 5 §6.1.1.1. A variable needs an address or TLS operator
in DW_AT_location. Address-bearing routines and labels use any of
low_pc, high_pc, entry_pc or ranges. -/
def Fact.Eligible (f : Fact) : Prop :=
  f.declaration = false ∧
    (f.tag = 0x39 ∨ PublicKind.types.allows f.tag ∨ f.tag ∈ [0x44, 0x46, 0x47, 0x4b] ∨
     (f.tag ∈ [0x0a, 0x1d, 0x2e] ∧ ∃ a ∈ f.attrs, a ∈ [0x11, 0x12, 0x52, 0x55]) ∨
     (f.tag = 0x34 ∧ 0x02 ∈ f.attrs ∧ (0x03 ∈ f.locationOps ∨ 0x9b ∈ f.locationOps)))
  deriving Decidable

def Fact.key (f : Fact) (name : List UInt8) : Key := ⟨name, f.unit, f.die, f.tag⟩

/-- Per-DIE profile, with no language-dependent deduplication. -/
def Required (fs : List Fact) (k : Key) : Prop :=
  ∃ f ∈ fs, f.Eligible ∧ k.name ∈ spellings .v5 f.tag f.name f.linkage ∧ f.key k.name = k

def expected (fs : List Fact) : List Key :=
  fs.flatMap fun f =>
    if f.Eligible then (spellings .v5 f.tag f.name f.linkage).map f.key else []

structure Claim where
  tab : Table
  name : List UInt8
  entry : Entry

def claims (tabs : List Table) : List Claim :=
  tabs.flatMap fun tab => tab.groups.flatMap fun g => g.entries.map fun x => ⟨tab, g.name, x⟩

def Claim.key (a : Claim) (u : Info.DebugUnit) : Key :=
  ⟨a.name, u.header.id, a.entry.die, a.entry.tag⟩

/-- Normalize split locators and local offsets to the actual owning unit.
The whole-table checker separately handles nameless entries and parents. -/
def collect (cat : Info.Catalog) (obj : Nat) : List Claim → Result (List Key)
  | [] => .ok []
  | a :: as => do
    let u ← owner cat obj a.entry.owner
    let ks ← collect cat obj as
    return a.key u :: ks

/-- A successful linked lookup, independently of the inventory algorithm. -/
def Found (c : Context) (obj : Nat) (tabs : List Table) (k : Key) : Prop :=
  ∃ tab ∈ tabs, ∃ x ∈ tab.lookup k.name, ∃ t,
    Describes c obj tab (some k.name) x t ∧
    k.unit = t.owner.header.id ∧ k.die = x.die ∧ k.tag = x.tag

/-- Select the full set of contributions before comparing. Exact set
equality detects both omissions and extras while ignoring repeated copies. -/
def verify (c : Context) (obj : Nat) (tabs : List Table) (keys : List Key)
    (fuel : Nat := 4096) : Result Unit := do
  audit (fun tab => check c obj tab fuel) tabs
  let actual ← collect c.info.catalog obj (claims tabs)
  if validate actual keys then return ()
  throw (.mismatch "name index coverage")

/-- Strict standard-tag profile for a caller-supplied, complete set of facts. -/
def verifyFacts (c : Context) (obj : Nat) (tabs : List Table) (fs : List Fact)
    (fuel : Nat := 4096) : Result Unit :=
  if fs.all (fun f => Info.knownTag .v5 f.tag) then verify c obj tabs (expected fs) fuel
  else .error (.invalid "unknown name coverage tag")

end Silmaril.Dwarf.Names.Inventory
