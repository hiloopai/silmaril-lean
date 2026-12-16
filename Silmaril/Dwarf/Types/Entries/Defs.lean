module

public import Silmaril.Dwarf.Types.Defs
public import Silmaril.Dwarf.Info.Defs
public import Silmaril.Dwarf.Location.Defs

/-! # Check static type layouts against a resolved catalog of DWARF entries -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Entries

/-- One selected closure. String resolution belongs to the object consumer. -/
structure Context where
  catalog : Info.Catalog
  targets : Array Info.Target
  name? : Info.Target → Info.Attribute → Option String
  origin : BitOrigin
  profile : Info.Profile := .standard

/-- A reference, including a type-unit signature, must select an actual bound DIE. -/
def Context.link? (c : Context) (src : Info.UnitId) (ref : Info.Reference) : Option Nat := do
  let target ← (c.catalog.resolve src ref).toOption
  c.targets.findIdx? (fun x => decide (x = target))

/-- DW_AT_type. The outer option distinguishes a broken link from an absent attribute. -/
def Context.type? (c : Context) (t : Info.Target) : Option (Option Nat) := do
  let some a := t.die.attribute 0x49 | return none
  let ref ← a.reference?
  return some (← c.link? t.owner.header.id ref)

/-- Only constant-class, nonnegative integers. A present expression cannot become absence. -/
def constant? (t : Info.Target) (code : Nat) : Option (Option Nat) := do
  let some a := t.die.attribute code | return none
  guard (Info.attributeClass .standard t.owner.header.version code a.form = some .constant)
  match a.value with
  | .unsigned n => return some n
  | .signed (.ofNat n) => return some n
  | _ => none

/-- Permit source coordinates, sibling links and names in addition to the listed attributes. -/
def permits (t : Info.Target) (codes : List Nat) : Bool :=
  t.die.attrs.all fun a => [0x01, 0x03, 0x39, 0x3a, 0x3b].contains a.name || codes.contains a.name

def children (t : Info.Target) : List Info.Target :=
  (t.owner.entries.filter (·.parent == some t.die.pos)).map fun d => ⟨t.owner, d⟩

def version (t : Info.Target) : Nat :=
  match t.owner.header.version with
  | .v4 => 4
  | .v5 => 5

/-- Constant instance members only. In particular declaration and external flags are excluded. -/
def Context.attributes? (c : Context) (t : Info.Target) : Option MemberAttrs := do
  guard (t.die.tag == 0x0d && !t.die.children && permits t [0x49, 0x38, 0x6b, 0x0c, 0x0b, 0x0d])
  let typeId ← (c.type? t).join
  let name ← (t.die.attribute 0x03).mapM (c.name? t)
  return {
    name, typeId
    dataMemberLocation := ← constant? t 0x38
    dataBitOffset := ← constant? t 0x6b
    bitOffset := ← constant? t 0x0c
    byteSize := ← constant? t 0x0b
    bitSize := ← constant? t 0x0d }

def Context.member? (c : Context) (g : Graph) (bytes : Nat) (t : Info.Target) :
    Option Member := do
  let a ← c.attributes? t
  let size ← g.bytes a.typeId
  a.normalize? (version t) c.origin bytes size

def encoding? : Nat → Option Encoding
  | 0x01 => some .address
  | 0x02 => some .boolean
  | 0x04 => some .float
  | 0x05 => some .signed
  | 0x06 => some .signedChar
  | 0x07 => some .unsigned
  | 0x08 => some .unsignedChar
  | _ => none

/-- Recover one layout observation. Only dependency sizes come from the proposed graph. -/
def Context.shape? (c : Context) (g : Graph) (t : Info.Target) : Option Shape := do
  let tag := t.die.tag
  match tag with
  | 0x24 =>
    guard (!t.die.children && permits t [0x3e, 0x0b])
    let encoding ← encoding? (← (constant? t 0x3e).join)
    return .base encoding (← (constant? t 0x0b).join)
  | 0x0f =>
    guard (!t.die.children && permits t [0x49, 0x0b])
    let size ← constant? t 0x0b
    return .pointer (size.getD t.owner.header.addressSize) (← c.type? t)
  | 0x16 | 0x26 | 0x35 | 0x37 =>
    guard (!t.die.children && permits t [0x49])
    let kind : Modifier := match tag with
      | 0x16 => .typedef | 0x26 => .const | 0x35 => .volatile | _ => .restrict
    let target ← (c.type? t).join
    return .modified kind (← g.lookup target).bytes target
  | 0x02 | 0x13 | 0x17 =>
    guard (permits t [0x0b])
    let kind : RecordKind := match tag with
      | 0x02 => .classType | 0x13 => .structureType | _ => .unionType
    let size ← (constant? t 0x0b).join
    return .record kind size (← (children t).mapM (c.member? g size))
  | _ => none

/-- Each candidate observation must be reproduced by its bound entry. -/
def Context.Reproduces (c : Context) (g : Graph) : Prop :=
  c.targets.size = g.types.size ∧
  (c.targets.toList.map fun t => (t.owner.header.id, t.die.pos)).Nodup ∧
  ∀ i : Fin c.targets.size,
    let t := c.targets[i.val]
    t.owner ∈ c.catalog.units ∧ t.die ∈ t.owner.entries ∧
      ∃ s ∈ (g.lookup i.val).toList, c.shape? g t = some s
  deriving Decidable

/-- Structural checks on supplied units, a uniquely resolved root, and independent layout truth. -/
def Context.Correct (c : Context) (src : Info.UnitId) (ref : Info.Reference)
    (g : Graph) (root : Nat) (key : Nat → Nat) (abi : ABI) (expected : Nat) : Prop :=
  (∀ u ∈ c.catalog.units, u.WellFormed c.profile) ∧
  (∃ t, c.targets[root]? = some t ∧ Info.Resolved c.catalog src ref t) ∧
  c.Reproduces g ∧ g.Correct root key abi expected

inductive Fault where
  | invalidUnit | unboundRoot | unsupportedOrWrongEntry | layout (e : Error)
  deriving DecidableEq, Repr

/-- Check a proposed graph against both decoded DIEs and independently supplied compiler types. -/
def Context.verify (c : Context) (src : Info.UnitId) (ref : Info.Reference)
    (g : Graph) (key : Nat → Nat) (abi : ABI) (expected : Nat) : Except Fault Nat :=
  if ¬∀ u ∈ c.catalog.units, u.check c.profile = true then .error .invalidUnit
  else match c.link? src ref with
  | none => .error .unboundRoot
  | some root =>
    if ¬c.Reproduces g then .error .unsupportedOrWrongEntry
    else match g.validate root key abi expected with
    | .error e => .error (.layout e)
    | .ok () => .ok root

/-- A whole object in memory on a low-bit-first little-endian target.
Supply the expected object address, field type and unsigned bits from independent state. -/
structure FieldQuery where
  path : List Selector
  object : Location.Expr .generic
  base : Nat
  typeKey : Nat
  value : Nat

def FieldQuery.locate (q : FieldQuery) (s : Span) : Location.Description :=
  .composite [⟨.memory q.object, s.width, s.start⟩]

def FieldQuery.expected (q : FieldQuery) (s : Span) : Location.Expected :=
  ⟨s.width, q.value, some [⟨.memory q.base, s.width, s.start⟩]⟩

/-- Field truth is stated with compiler layout coordinates at an independent machine snapshot. -/
def FieldQuery.TrueAt (q : FieldQuery) (abi : ABI) (root : Nat)
    (m : Location.Machine) (fb : Option Nat) : Prop :=
  ∃ s, project? abi root q.path = some s ∧ s.typeId = q.typeKey ∧
    Location.LocalTrue (q.locate s) m fb (q.expected s)

inductive FieldFault where
  | types (e : Fault)
  | unsupportedOrigin
  | noField
  | location (e : Location.Fault)
  deriving DecidableEq, Repr

/-- Validate the DIE graph, select the field and check its exact memory slice and bits. -/
def Context.verifyField (c : Context) (src : Info.UnitId) (ref : Info.Reference)
    (g : Graph) (key : Nat → Nat) (abi : ABI) (expected : Nat)
    (q : FieldQuery) (m : Location.Machine) (fb : Option Nat) : Except FieldFault Bool := do
  let root ← (c.verify src ref g key abi expected).mapError FieldFault.types
  unless c.origin == .low do throw .unsupportedOrigin
  let some s := project? g.lookup root q.path | throw .noField
  if key s.typeId != q.typeKey then return false
  (Location.verify (q.locate s) m fb (q.expected s)).mapError FieldFault.location

end Silmaril.Dwarf.Types.Entries
