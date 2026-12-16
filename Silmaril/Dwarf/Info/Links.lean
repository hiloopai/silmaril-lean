module

public import Silmaril.Dwarf.Info.Decode

/-! # DWARF 4/5 reference domains and external object identities -/

@[expose] public section
namespace Silmaril.Dwarf.Info

/-- Reject duplicates even when two pieces of evidence have identical contents. -/
def select {α : Type} (what : String) (xs : List α) (test : α → Bool) : Except Error α :=
  match xs.filter test with
  | [] => .error (.missing what)
  | [x] => .ok x
  | _ => .error (.ambiguous what)

/-- Exactly one occurrence matches, a stronger requirement than uniqueness of the value. -/
def Selected {α : Type} (xs : List α) (test : α → Bool) (x : α) : Prop :=
  xs.filter test = [x]

/-- DWARF 5 §7.3.6. The checksum is an opaque producer-supplied identifier. -/
structure Supplement where
  objectId : Nat
  isSupplementary : Bool
  filename : List UInt8
  checksum : List UInt8
  deriving DecidableEq, Repr

def decodeSupplement (e : Wire.Endian) (obj : Nat) (data : ByteArray) :
    Except Error Supplement := do
  let (ver, c) ← Read.field (Wire.uint e 2) (Wire.Cursor.ofBytes data)
  unless ver == 5 do throw (.unsupported "supplement version" ver)
  let (flag, c) ← Read.field (Wire.uint e 1) c
  if flag > 1 then throw (.invalid "supplement flag")
  let (name, c) ← Read.stringBytes c
  unless name.isEmpty == (flag == 1) do throw (.invalid "supplement name")
  let (len, c) ← Read.field Wire.uleb c
  unless len == c.remaining do throw (.invalid "supplement checksum length")
  return ⟨obj, flag == 1, name, c.bytes⟩

structure Catalog where
  units : List DebugUnit
  supplements : List Supplement := []

def Supplement.matches (obj : Nat) (checksum : List UInt8) (d : Supplement) : Bool :=
  d.isSupplementary && d.objectId != obj && d.checksum == checksum

/-- Identity evidence for two distinct objects with a common nonempty identifier. -/
def Catalog.Paired (cat : Catalog) (primary supplementary : Nat) : Prop :=
  ∃ src dst : Supplement, Selected cat.supplements (·.objectId == primary) src ∧
    Selected cat.supplements (Supplement.matches primary src.checksum) dst ∧
    src.isSupplementary = false ∧ dst.isSupplementary = true ∧
    dst.objectId = supplementary ∧ supplementary ≠ primary ∧
    src.checksum ≠ [] ∧ dst.checksum = src.checksum

/-- A present but empty checksum is legal on the wire. It cannot establish identity. -/
def Catalog.supplementFor (cat : Catalog) (obj : Nat) : Except Error Nat := do
  let src ← select "primary descriptor" cat.supplements (·.objectId == obj)
  if src.isSupplementary || src.filename.isEmpty then throw (.invalid "primary descriptor")
  if src.checksum.isEmpty then throw (.missing "supplement checksum")
  let dst ← select "supplement checksum" cat.supplements (Supplement.matches obj src.checksum)
  let _ ← select "supplementary descriptor" cat.supplements (·.objectId == dst.objectId)
  unless dst.filename.isEmpty do throw (.invalid "supplementary descriptor")
  return dst.objectId

/-- Pair skeleton and full units in the supplied catalog in either direction.
No search by pathname, inheritance of string bases or filesystem access. -/
def Catalog.splitPair (cat : Catalog) (id : Nat) : Except Error (DebugUnit × DebugUnit) := do
  let sk ← select "skeleton" cat.units (·.header.kind == .skeleton id)
  let cu ← select "split compilation unit" cat.units (·.header.kind == .splitCompile id)
  if sk.header.id.objectId == cu.header.id.objectId then throw (.invalid "split object")
  return (sk, cu)

inductive Reference where
  | unitRelative (displacement : Nat)
  | sectionRelative (offset : Nat)
  | signature (sig : Nat)
  | supplementary (offset : Nat)
  deriving DecidableEq, Repr

def Attribute.reference? (a : Attribute) : Option Reference :=
  match a.form, a.value with
  | 0x10, .unsigned n => some (.sectionRelative n)
  | 0x11, .unsigned n | 0x12, .unsigned n | 0x13, .unsigned n | 0x14, .unsigned n
  | 0x15, .unsigned n => some (.unitRelative n)
  | 0x20, .unsigned n => some (.signature n)
  | 0x1c, .unsigned n | 0x24, .unsigned n => some (.supplementary n)
  | _, _ => none

/-- The search domain after resolving external identity. -/
inductive Destination where
  | within (unitId : UnitId) (displacement : Nat)
  | info (objectId pos : Nat)
  | primary (objectId sig : Nat)
  deriving DecidableEq, Repr

def Catalog.destination (cat : Catalog) (src : UnitId) : Reference → Except Error Destination
  | .unitRelative n => .ok (.within src n)
  | .sectionRelative n =>
    if src.space == .dwo then .error (.invalid "ref_addr in split object")
    else .ok (.info src.objectId n)
  | .signature sig => .ok (.primary src.objectId sig)
  | .supplementary n =>
    if src.space != .info then .error (.invalid "supplementary reference domain")
    else (cat.supplementFor src.objectId).map (fun obj => .info obj n)

/-- Select on header interval *before* looking for the DIE, so overlapping
contributions cannot silently break ties. A signature selects the TU first. -/
def Destination.owns (dst : Destination) (u : DebugUnit) : Bool :=
  let h := u.header
  match dst with
  | .within id _ => h.id == id
  | .info obj pos => h.id.objectId == obj && h.id.space == .info &&
    h.id.start ≤ pos && pos < h.stop
  | .primary obj sig => h.id.objectId == obj && h.kind.primary.any (·.1 == sig)

def Destination.position (dst : Destination) (u : DebugUnit) : Option Nat :=
  match dst with
  | .within id n => some (id.start + n)
  | .info _ pos => some pos
  | .primary .. => u.header.kind.primary.map (fun t => u.header.id.start + t.2)

/-- Use section-relative DIE starts. An in-range byte inside an attribute
or a null entry does not identify a DIE. -/
structure Target where
  owner : DebugUnit
  die : Die
  deriving DecidableEq, Repr

def Catalog.lookup (cat : Catalog) (dst : Destination) : Except Error Target :=
  match select "target unit" cat.units dst.owns with
  | .error err => .error err
  | .ok u =>
    match select "DIE start" u.entries (fun d => dst.position u == some d.pos) with
    | .error err => .error err
    | .ok d => .ok ⟨u, d⟩

def Catalog.resolve (cat : Catalog) (src : UnitId) (ref : Reference) : Except Error Target := do
  let _ ← select "source unit" cat.units (·.header.id == src)
  cat.lookup (← cat.destination src ref)

/-- Independent uniqueness and position obligations for a resolved destination. -/
def AtDestination (cat : Catalog) (dst : Destination) (t : Target) : Prop :=
  Selected cat.units dst.owns t.owner ∧
    Selected t.owner.entries (fun d => dst.position t.owner == some d.pos) t.die

def Resolved (cat : Catalog) (src : UnitId) (ref : Reference) (t : Target) : Prop :=
  ∃ u dst, Selected cat.units (·.header.id == src) u ∧
    cat.destination src ref = .ok dst ∧ AtDestination cat dst t

/-- All reference-valued attributes, including forward links. No recursive
following is needed, so mutual type references are permitted. -/
def Catalog.references (cat : Catalog) : List (UnitId × Reference) :=
  cat.units.flatMap fun u => u.entries.flatMap fun d =>
    d.attrs.filterMap fun a => a.reference?.map (fun r => (u.header.id, r))

def Catalog.linked (cat : Catalog) : Prop :=
  ∀ r ∈ cat.references, ∃ t, Resolved cat r.1 r.2 t

/-- Apply to structurally checked units. Preserves the first lookup failure. -/
def Catalog.checkLinks (cat : Catalog) : Except Error Unit :=
  cat.references.forM fun r => do
    let _ ← cat.resolve r.1 r.2
    pure ()

end Silmaril.Dwarf.Info
