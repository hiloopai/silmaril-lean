module

public import Silmaril.Dwarf.Package.Units.Defs
public import Silmaril.Dwarf.Types.Signatures.Defs
public import Silmaril.Dwarf.Types.Entries.Closure.Defs

/-! # Package identity, type signatures, executable skeletons and ABI comparison -/

@[expose] public section
namespace Silmaril.Dwarf.Package
open Types (BitOrigin)
open Types.Entries.Closure (Table Compiler)

structure Config where
  profile : Info.Profile := .standard
  gccProxies : Bool := false
  signatureFuel : Nat := 4096
  deriving Repr

/-- Use one physical object ID for the package. This permits cross-partition
signature links while unit-relative references remain confined to their owner. -/
structure Bundle where
  src : Input
  config : Config
  dir : Directory
  rows : List UnitRow

def Bundle.info (b : Bundle) : Info.Context :=
  ⟨{ units := b.rows.map UnitRow.unit }, fun _ => b.src.sections, b.src.endian⟩

def Bundle.types (b : Bundle) : Types.Signatures.Context :=
  ⟨b.info, b.config.profile, b.config.gccProxies⟩

def Bundle.Valid (b : Bundle) : Prop :=
  b.dir.Encoded b.src ∧ b.rows.map UnitRow.key = b.dir.keys ∧
  (∀ r ∈ b.rows, r.Backed b.src b.dir b.config.profile) ∧
  ∃ ts, Types.Signatures.Checked b.types ts

/-- Validate both index images, partition extents, every split header and
DIE, all catalog references and each primary type's recomputed signature. -/
def read (src : Input) (cfg : Config := {}) : Except Fault Bundle := do
  let d ← (directory src).mapError Fault.index
  let rows ← d.keys.mapM (readUnit src d cfg.profile)
  let b := Bundle.mk src cfg d rows
  let _ ← (b.types.verifyCatalog cfg.signatureFuel).mapError Fault.catalog
  return b

/-- Load both indexes and backing bytes through the same package section
table. CU index is required even when physically empty. -/
def readSections (objectId : Nat) (endian : Wire.Endian) (sections : Sections)
    (cfg : Config := {}) : Except Fault Bundle :=
  match sections .cuIndex with
  | none => .error (.index (.malformed "missing CU index"))
  | some cu => read ⟨objectId, endian, sections, cu, sections .tuIndex⟩ cfg

/-- Executable identity and sections are independent inputs. Section relocations
must already have been applied. No filesystem search or path-based inference. -/
structure Executable where
  id : Nat
  sections : Sections

structure Pair where
  skeleton : Info.DebugUnit
  split : Info.DebugUnit
  deriving Repr, DecidableEq

/-- DWARF 5 §3.1.3, corrected by issue 221203.1. In particular, neither
the string offsets base nor the range lists base is inherited. -/
def inherited : List Nat := [0x11, 0x12, 0x55, 0x10, 0x1b, 0x73]

/-- Keep the owning unit with the attribute. An inherited offset indexes
the executable, never the split unit's contribution. -/
def Pair.attribute? (pair : Pair) (name : Nat) : Option (Info.UnitId × Info.Attribute) :=
  let owner := if name ∈ inherited then pair.skeleton else pair.split
  (owner.root.attribute name).map fun a => (owner.header.id, a)

/-- Bind an expected skeleton offset and DWO ID to actual units in different objects. -/
def Pair.Matches (pair : Pair) (b : Bundle) (exe : Executable)
    (us : List Info.DebugUnit) (offset id : Nat) : Prop :=
  pair.skeleton ∈ us ∧ pair.split ∈ b.info.catalog.units ∧
  pair.skeleton.header.id = ⟨exe.id, .info, offset⟩ ∧
  pair.skeleton.header.kind = .skeleton id ∧ pair.split.header.kind = .splitCompile id ∧
  pair.split.header.id.objectId = b.src.objectId ∧
  pair.skeleton.header.addressSize = pair.split.header.addressSize
  deriving Decidable

def Bundle.pair (b : Bundle) (exe : Executable) (offset id : Nat) : Except Fault Pair :=
  match Info.decode b.config.profile b.src.endian exe.sections exe.id .info with
  | .error e => .error (.catalog e)
  | .ok us =>
    let cat : Info.Catalog := { units := us ++ b.info.catalog.units }
    match cat.splitPair id with
    | .error e => .error (.catalog e)
    | .ok (sk, cu) =>
      let pair := Pair.mk sk cu
      if pair.Matches b exe us offset id then .ok pair else .error (.skeleton id)

def Pair.Backed (pair : Pair) (b : Bundle) (exe : Executable) (offset id : Nat) : Prop :=
  ∃ us data, Info.decode b.config.profile b.src.endian exe.sections exe.id .info = .ok us ∧
    exe.sections .info = some data ∧ pair.Matches b exe us offset id ∧
    pair.skeleton.header.Encoded b.src.endian data ∧
    Info.Payload.UnitBytes exe.sections b.src.endian data pair.skeleton ∧
    Info.Selected (us ++ b.info.catalog.units) (·.header.kind == .skeleton id) pair.skeleton ∧
    Info.Selected (us ++ b.info.catalog.units) (·.header.kind == .splitCompile id) pair.split ∧
    exe.id ≠ b.src.objectId

inductive TypeFault where
  | missingSource
  | link (e : Info.Error)
  | storage (e : Types.Entries.Closure.Issue)
  deriving Repr

/-- Validate the actual type link on a selected package variable or member.
At the root, allow the declaration indirection supported by Signatures. -/
def Bundle.verifyType (b : Bundle) (source : Info.Target) (expected : Nat) (origin : BitOrigin)
    (key : Table → Nat → Nat) (ir : Compiler) : Except TypeFault (Info.Target × Table) :=
  if source ∉ Types.Entries.Closure.catalogEntries b.info.catalog then .error .missingSource
  else match (source.die.attribute 0x49).bind Info.Attribute.reference? with
  | none => .error .missingSource
  | some ref =>
    match b.types.resolveType source.owner.header.id ref with
    | .error e => .error (.link e)
    | .ok t =>
      match Types.Entries.Closure.verify b.info [(t, expected)] origin key ir b.config.profile with
      | .error e => .error (.storage e)
      | .ok g => .ok (t, g)

end Silmaril.Dwarf.Package
