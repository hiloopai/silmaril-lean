module

public import Silmaril.Dwarf.Package.Partitions.Defs
public import Silmaril.Dwarf.Info.Defs
public import Silmaril.Dwarf.Info.Payload.Defs

/-! # Decode split units in bounded partitions before giving them package coordinates -/

@[expose] public section
namespace Silmaril.Dwarf.Package

def Key.matches (key : Key) : Info.Kind → Bool
  | .splitCompile id => key == ⟨.cu, id⟩
  | .splitType sig _ => key == ⟨.tu, sig⟩
  | _ => false

/-- Local section offsets in v5 split DIEs. Skeleton-owned address bases
cannot be encoded this way (erratum 221203.1). -/
def destination : Info.Class → Option Wire.Section
  | .lineptr => some .line
  | .loclist | .loclistsptr => some .loclists
  | .rnglist | .rnglistsptr => some .rnglists
  | .stroffsetsptr => some .strOffsets
  | .macptr => some .macroInfo
  | _ => none

/-- One partition and its decoded unit. The string pool remains package-wide. -/
structure Local where
  src : Input
  directory : Directory
  key : Key
  raw : Info.DebugUnit

def Local.sections (l : Local) : Sections := l.directory.partition l.key l.src.sections

def Local.info (l : Local) : Info.Context :=
  ⟨{ units := [l.raw] }, fun _ => l.sections, l.src.endian⟩

/-- Resolve indexed strings inside this row, then expose their exact octets
as literals. This avoids sharing an implicit string base between units. -/
def Local.attribute? (l : Local) (a : Info.Attribute) : Option Info.Attribute :=
  if a.form = 0x17 then do
    let .unsigned off := a.value | none
    let cls ← Info.attributeClass .standard .v5 a.name a.form
    let s ← destination cls
    let pos ← l.directory.translate? l.key ⟨s, off⟩ 1
    return { a with value := .unsigned pos.value }
  else if (Info.formClasses .v5 a.form).contains .string then do
    let bs ← (l.info.string l.raw a).toOption
    return ⟨a.name, 0x08, .octets bs⟩
  else some a

def Local.die? (l : Local) (base : Nat) (d : Info.Die) : Option Info.Die := do
  let attrs ← d.attrs.mapM l.attribute?
  return { d with attrs, pos := base + d.pos, stop := base + d.stop
                  parent := d.parent.map (base + ·) }

def Local.event? (l : Local) (base : Nat) : Info.Event → Option Info.Event
  | .close pos stop => some (.close (base + pos) (base + stop))
  | .entry d => (l.die? base d).map .entry

/-- Analytical view only. Original lengths, tags, reference displacements
and TU primary displacements are preserved. No rewritten bytes are emitted. -/
def Local.view? (l : Local) (base : Nat) : Option Info.DebugUnit := do
  let h := l.raw.header
  let atTable ← l.directory.translate? l.key ⟨.abbrev, h.abbrevOffset⟩ 1
  let header := { h with id.start := base, stop := base + h.stop, abbrevOffset := atTable.value }
  return ⟨header, ← l.die? base l.raw.root, ← l.raw.body.mapM (l.event? base)⟩

structure UnitRow where
  key : Key
  raw : Info.DebugUnit
  unit : Info.DebugUnit
  deriving Repr, DecidableEq

/-- The information contribution consists of exactly one split unit whose
real ID or type signature agrees with the index key. -/
def Identifies (src : Input) (key : Key) (cell : Entry) (raw : Info.DebugUnit) : Prop :=
  raw.header.version = .v5 ∧ raw.header.id = ⟨src.objectId, .dwo, 0⟩ ∧
  raw.header.stop = cell.size ∧ key.matches raw.header.kind
  deriving Decidable

inductive Fault where
  | index (e : Wire.Issue)
  | decode (key : Key) (e : Info.Error)
  | identity (key : Key)
  | relocation (key : Key)
  | catalog (e : Info.Error)
  | skeleton (id : Nat)
  deriving Repr

/-- Mandatory exact-length, single-unit decoding. Decode all DIEs with
partition-local abbreviations before relocating any coordinate. -/
def readUnit (src : Input) (d : Directory) (p : Info.Profile) (key : Key) :
    Except Fault UnitRow :=
  match d.cell? key .info with
  | none => .error (.identity key)
  | some x =>
    match Info.decode p src.endian (d.partition key src.sections) src.objectId .dwo with
    | .error e => .error (.decode key e)
    | .ok [raw] =>
      if Identifies src key x raw then
        match (Local.mk src d key raw).view? x.start.value with
        | some u => .ok ⟨key, raw, u⟩
        | none => .error (.relocation key)
      else .error (.identity key)
    | .ok _ => .error (.identity key)

/-- Exact header and DIE payloads come from the original bounded slice.
The analytical view has a distinct, package-wide unit identity. -/
def UnitRow.Backed (r : UnitRow) (src : Input) (d : Directory) (p : Info.Profile) : Prop :=
  let l := Local.mk src d r.key r.raw
  ∃ x data, d.cell? r.key .info = some x ∧ l.sections .info = some data ∧
    Identifies src r.key x r.raw ∧ r.raw.WellFormed p ∧
    r.raw.header.Encoded src.endian data ∧ Info.Payload.UnitBytes l.sections src.endian data r.raw ∧
    l.view? x.start.value = some r.unit

end Silmaril.Dwarf.Package
