module

public import Silmaril.Dwarf.Names.Links.Spelling
public import Silmaril.Dwarf.Info.Traversal.Defs

/-! # Check DWARF 4 and 5 name-index claims against an independent DIE catalog -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Links
open Index

/-- A nonempty path of decreasing DIE positions, skipping only unindexed DIEs. -/
inductive Nearest (u : Info.DebugUnit) (indexed : List Nat) (dest : Nat) : Info.Die → Prop
  | hit {d} (edge : d.parent = some dest) (lt : dest < d.pos) : Nearest u indexed dest d
  | via {d p} (edge : d.parent = some p.pos) (lt : p.pos < d.pos)
      (skip : p.pos ∉ indexed) (unique : Info.Selected u.entries (·.pos == p.pos) p)
      (rest : Nearest u indexed dest p) : Nearest u indexed dest d

def walk (u : Info.DebugUnit) (indexed : List Nat) (dest : Nat) (d : Info.Die) :
    Nat → Result Unit
  | 0 => .error (.invalid "ancestor limit")
  | k + 1 => do
    let some n := d.parent | throw (.mismatch "no such ancestor")
    unless n < d.pos do throw (.invalid "nondecreasing parent")
    if n = dest then return ()
    if n ∈ indexed then throw (.mismatch "skipped indexed parent")
    let p ← Info.select "ancestor" u.entries (·.pos == n)
    walk u indexed dest p k

/-- Compare resolved units, including distinct locators for the same foreign TU. -/
def positions (cat : Info.Catalog) (obj : Nat) (es : List Entry) (u : Info.DebugUnit) : List Nat :=
  (es.filter fun x => decide (Refers cat obj x.owner u)).map fun x => u.header.id.start + x.die

def ParentMatches (cat : Info.Catalog) (obj : Nat) (es : List Entry) (t : Info.Target)
    (pos : Nat) : Prop :=
  ∃ p dst, Info.Selected es (·.pos == pos) p ∧ AtDie cat obj p.owner p.die dst ∧
    dst.owner = t.owner ∧ Nearest t.owner (positions cat obj es t.owner) dst.die.pos t.die

def checkParent (cat : Info.Catalog) (obj : Nat) (es : List Entry) (t : Info.Target)
    (pos : Nat) : Result Unit := do
  let p ← Info.select "pool parent" es (·.pos == pos)
  let dst ← target cat obj p.owner p.die
  unless dst.owner = t.owner do throw (.mismatch "cross-unit parent")
  walk t.owner (positions cat obj es t.owner) dst.die.pos t.die t.owner.entries.length

def audit {α : Type} (f : α → Result Unit) : List α → Result Unit
  | [] => .ok ()
  | x :: xs => do f x; audit f xs

/-- One row per pool entry, including nameless entries reached from parents. -/
def rows (tab : Table) : List (Option (List UInt8) × Entry) :=
  tab.groups.flatMap (fun g => g.entries.map fun x => (some g.name, x)) ++
    tab.nameless.map fun x => (none, x)

def Describes (c : Context) (obj : Nat) (tab : Table) (name : Option (List UInt8))
    (x : Entry) (t : Info.Target) : Prop :=
  AtDie c.info.catalog obj x.owner x.die t ∧ x.tag = t.die.tag ∧
    (∀ bs ∈ name.toList, Spells c.info .v5 t bs) ∧
    (∀ pos ∈ x.parentOffset?.toList, ParentMatches c.info.catalog obj tab.entries t pos) ∧
    ∀ h ∈ x.typeHash.toList, HashMatches c t h

def checkEntry (c : Context) (obj : Nat) (tab : Table) (name : Option (List UInt8))
    (x : Entry) (fuel : Nat := 4096) : Result Info.Target := do
  let t ← target c.info.catalog obj x.owner x.die
  unless x.tag = t.die.tag do throw (.mismatch "indexed tag")
  audit (fun bs => checkName c.info .v5 t bs fuel) name.toList
  audit (checkParent c.info.catalog obj tab.entries t) x.parentOffset?.toList
  audit (fun h => checkHash c t h fuel) x.typeHash.toList
  return t

/-- The unit lists include unused units. A signature can occur in several
split objects. Each actual reference must resolve uniquely after applying its locator. -/
def Listed (cat : Info.Catalog) (obj : Nat) (us : Units) : Prop :=
  (∀ i ∈ us.cu, ∃ u ∈ cat.units, Refers cat obj (.cu i) u) ∧
  (∀ i ∈ us.tu, ∃ u ∈ cat.units, Refers cat obj (.tu i) u) ∧
  ∀ sig ∈ us.foreign, ∃ u ∈ cat.units, Refers cat obj (.foreign sig none) u
  deriving Decidable

/-- Different units of the same section cannot overlap. -/
def Separate (u v : Info.DebugUnit) : Prop :=
  u.header.id.objectId ≠ v.header.id.objectId ∨ u.header.id.space ≠ v.header.id.space ∨
  u.header.stop ≤ v.header.id.start ∨ v.header.stop ≤ u.header.id.start
  deriving Decidable

def SoundUnits (c : Context) : Prop :=
  c.info.catalog.units.Pairwise Separate ∧ ∀ u ∈ c.info.catalog.units, u.WellFormed c.profile

def checkUnits (c : Context) : Result Unit :=
  if c.info.catalog.units.Pairwise Separate ∧ ∀ u ∈ c.info.catalog.units, u.check c.profile = true
  then .ok () else .error (.invalid "catalog structure")

def Linked (c : Context) (obj : Nat) (tab : Table) : Prop :=
  SoundUnits c ∧ tab.Valid ∧ Listed c.info.catalog obj tab.units ∧
    ∀ row ∈ rows tab, ∃ t, Describes c obj tab row.1 row.2 t

/-- Validate every advertised claim. A missing name requires a separate
coverage obligation against the expected emissions of a compiler. -/
def check (c : Context) (obj : Nat) (tab : Table) (fuel : Nat := 4096) : Result Unit := do
  checkUnits c
  unless tab.Valid ∧ Listed c.info.catalog obj tab.units do throw (.invalid "index layout or units")
  audit (fun row => do
    let _ ← checkEntry c obj tab row.1 row.2 fuel
    pure ()) (rows tab)

inductive PublicKind where
  | names | types
  deriving DecidableEq, Repr

/-- Global functions, objects and constants, or DWARF 4 type entries. -/
def PublicKind.allows (k : PublicKind) (tag : Nat) : Bool :=
  match k with
  | .names => [0x2e, 0x34, 0x27].contains tag
  | .types => Types.Signatures.typeTag tag ||
    [0x12, 0x20, 0x29, 0x2d, 0x31, 0x38, 0x3b, 0x40, 0x43].contains tag

def PublicClaim (c : Context) (obj : Nat) (k : PublicKind) (s : PublicSet) (x : Symbol) : Prop :=
  ∃ t, AtDie c.info.catalog obj (.cu s.unit) x.die t ∧ x.unit = s.unit ∧
    k.allows t.die.tag ∧ Spells c.info .v4 t x.name

def PublicLinked (c : Context) (obj : Nat) (k : PublicKind) (s : PublicSet) : Prop :=
  SoundUnits c ∧ (∃ u, Identifies c.info.catalog obj (.cu s.unit) u ∧
    u.header.kind = .compile ∧ u.header.stop = s.unit + s.size) ∧
    ∀ x ∈ s.symbols, PublicClaim c obj k s x

def checkPublic (c : Context) (obj : Nat) (k : PublicKind) (s : PublicSet)
    (fuel : Nat := 4096) : Result Unit := do
  checkUnits c
  let u ← owner c.info.catalog obj (.cu s.unit)
  unless u.header.kind = .compile ∧ u.header.stop = s.unit + s.size do
    throw (.mismatch "public CU extent")
  audit (fun x => do
    let t ← target c.info.catalog obj (.cu s.unit) x.die
    unless x.unit = s.unit ∧ k.allows t.die.tag = true do throw (.mismatch "public entry kind")
    checkName c.info .v4 t x.name fuel) s.symbols

/-- Form a single-object catalog by traversing .debug_info and .debug_abbrev.
For split objects build a combined catalog from the individual traversals. -/
def localObject (p : Info.Profile) (e : Wire.Endian) (obj : Nat) (sections : Info.Sections) :
    Result Context := do
  let idx ← Info.Traversal.decode p e sections obj .info
  return { profile := p, info := ⟨{ units := idx.units }, fun _ => sections, e⟩ }

/-- Read one contribution with the selected object's string section.
Keep grammar failures distinct from failures of semantic linkage. -/
def readChecked (c : Context) (obj : Nat) (src : Wire.Cursor)
    (profile : Index.Profile := .standard) (fuel : Nat := 4096) :
    Except (Wire.Issue ⊕ Info.Error) (Table × Wire.Cursor) :=
  match c.info.sections obj .str with
  | none => .error (.inl (.field .missingSection))
  | some str =>
    match (Index.read c.info.endian str profile).run src with
    | .error err => .error (.inl err)
    | .ok (tab, rest) =>
      match check c obj tab fuel with
      | .error err => .error (.inr err)
      | .ok () => .ok (tab, rest)

end Silmaril.Dwarf.Names.Links
