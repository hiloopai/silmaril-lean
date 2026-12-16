module

public import Silmaril.Dwarf.Wire.Defs
public import Silmaril.Dwarf.Info.Schema

/-! # Unit and DIE structure (DWARF 4/5 §§2–3 and 7.5) -/

@[expose] public section
namespace Silmaril.Dwarf.Info

/-- Object identifiers are assigned by the caller. DWO offsets refer to a single
standalone split object. V4 type units occupy a separate section. -/
inductive Space where
  | info | types | dwo
  deriving DecidableEq, Repr

structure UnitId where
  objectId : Nat
  space : Space
  start : Nat
  deriving DecidableEq, Repr

inductive Kind where
  | compile | partialUnit
  | skeleton (dwoId : Nat) | splitCompile (dwoId : Nat)
  | typeUnit (signature displacement : Nat) | splitType (signature displacement : Nat)
  deriving DecidableEq, Repr

def Kind.primary : Kind → Option (Nat × Nat)
  | .typeUnit s n | .splitType s n => some (s, n)
  | _ => none

def Kind.rootTag : Kind → Nat
  | .compile | .splitCompile _ => 0x11
  | .partialUnit => 0x3c
  | .skeleton _ => 0x4a
  | .typeUnit .. | .splitType .. => 0x41

structure Header where
  id : UnitId
  version : Version
  format : Wire.Format
  addressSize : Nat
  abbrevOffset : Nat
  kind : Kind
  stop : Nat
  deriving DecidableEq, Repr

/-- Absolute section offset immediately following the unit header. -/
def Header.first (h : Header) : Nat :=
  let extra := match h.kind with
    | .compile | .partialUnit => 0
    | .skeleton _ | .splitCompile _ => 8
    | .typeUnit .. | .splitType .. => 8 + h.format.offsetSize
  h.id.start + h.format.lengthSize + (if h.version == .v4 then 3 else 4) +
    h.format.offsetSize + extra

def Header.allowed (h : Header) : Bool :=
  [1, 2, 4, 8].contains h.addressSize &&
  match h.kind with
  | .compile | .partialUnit => h.id.space == .info
  | .typeUnit .. => h.id.space == (if h.version == .v4 then .types else .info)
  | .skeleton _ => h.version == .v5 && h.id.space == .info
  | .splitCompile _ | .splitType .. => h.version == .v5 && h.id.space == .dwo

/-- Preserve blocks, expression bytes and raw strings (without their terminators).
Fixed-width constants retain their unsigned bit pattern. -/
inductive Value where
  | unsigned (n : Nat) | signed (n : Int) | octets (bytes : List UInt8)
  deriving DecidableEq, Repr

structure Attribute where
  name : Nat
  /-- Final form after any indirections. -/
  form : Nat
  value : Value
  deriving DecidableEq, Repr

def Attribute.compatible (p : Profile) (h : Header) (a : Attribute) : Bool :=
  (attributeClass p h.version a.name a.form).isSome &&
  !(h.id.space == .dwo && (a.name == 0x73 || [0x0e, 0x10, 0x1c, 0x1d, 0x1f, 0x24].contains a.form)) &&
  match a.form, a.value with
  | 0x0d, .signed _ | 0x21, .signed _ => true
  | 0x08, .octets bs => !bs.contains 0
  | 0x03, .octets _ | 0x04, .octets _ | 0x09, .octets _ | 0x0a, .octets _
  | 0x18, .octets _ => true
  | 0x19, .unsigned n => n == 1
  | f, .unsigned _ => ![0x03, 0x04, 0x08, 0x09, 0x0a, 0x0d, 0x18, 0x21].contains f
  | _, _ => false

/-- DIE positions and parent links are absolute in the unit's logical section. -/
structure Die where
  pos : Nat
  stop : Nat
  parent : Option Nat
  code : Nat
  tag : Nat
  children : Bool
  attrs : List Attribute
  deriving DecidableEq, Repr

def Die.attribute (d : Die) (name : Nat) : Option Attribute :=
  d.attrs.find? (·.name == name)

def Die.opens (d : Die) (parents : List Nat) : List Nat :=
  if d.children then d.pos :: parents else parents

def Die.Fits (p : Profile) (h : Header) (d : Die) (pos : Nat) (parent : Option Nat) : Prop :=
  d.pos = pos ∧ d.pos < d.stop ∧ d.stop ≤ h.stop ∧ d.parent = parent ∧
  d.code ≠ 0 ∧ knownTag h.version d.tag ∧ (d.attrs.map Attribute.name).Nodup ∧
  ∀ a ∈ d.attrs, a.compatible p h

instance (p h d pos parent) : Decidable (Die.Fits p h d pos parent) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Null DIEs close child lists. They are never reference targets. -/
inductive Event where
  | entry (d : Die)
  | close (pos stop : Nat)
  deriving DecidableEq, Repr

/-- The parent is supplied by the tree walker and occupies no wire bytes. -/
def Event.withParent (ev : Event) (parent : Option Nat) : Event :=
  match ev with
  | .entry d => .entry { d with parent }
  | .close i j => .close i j

def Event.die? : Event → Option Die
  | .entry d => some d
  | .close .. => none

structure DebugUnit where
  header : Header
  root : Die
  body : List Event
  deriving DecidableEq, Repr

def DebugUnit.entries (u : DebugUnit) : List Die :=
  u.root :: u.body.filterMap Event.die?

/-- Declarative grammar for a sequence of open child lists.
Every step occupies a nonempty span starting at the preceding end. -/
inductive Forest (p : Profile) (h : Header) : Nat → List Nat → List Event → Prop
  | done : Forest p h h.stop [] []
  | close {pos stop parent parents rest} (progress : pos < stop)
      (tail : Forest p h stop parents rest) :
      Forest p h pos (parent :: parents) (.close pos stop :: rest)
  | entry {pos parent parents rest} {d : Die} (fits : d.Fits p h pos (some parent))
      (nested : d.tag ∉ [0x11, 0x3c, 0x41, 0x4a])
      (tail : Forest p h d.stop (d.opens (parent :: parents)) rest) :
      Forest p h pos (parent :: parents) (.entry d :: rest)

def checkForest (p : Profile) (h : Header) : Nat → List Nat → List Event → Bool
  | pos, [], [] => pos == h.stop
  | pos, _ :: ps, .close start stop :: rest =>
    pos == start && pos < stop && checkForest p h stop ps rest
  | pos, top :: ps, .entry d :: rest =>
    decide (d.Fits p h pos (some top)) && decide (d.tag ∉ [0x11, 0x3c, 0x41, 0x4a]) &&
      checkForest p h d.stop (d.opens (top :: ps)) rest
  | _, _, _ => false

/-- Primary type offsets must designate non-root entries. -/
def DebugUnit.headerMatches (u : DebugUnit) : Bool :=
  u.header.allowed && u.root.tag == u.header.kind.rootTag &&
  match u.header.kind with
  | .skeleton _ => !u.root.children && (u.root.attribute 0x76).isSome
  | .typeUnit _ n | .splitType _ n =>
    u.body.any fun e => e.die?.any (·.pos == u.header.id.start + n)
  | _ => true

/-- Structural well-formedness, independent of the byte decoder or reference resolver. -/
def DebugUnit.WellFormed (p : Profile) (u : DebugUnit) : Prop :=
  u.headerMatches ∧ u.root.Fits p u.header u.header.first none ∧
    Forest p u.header u.root.stop (u.root.opens []) u.body

def DebugUnit.check (p : Profile) (u : DebugUnit) : Bool :=
  u.headerMatches && decide (u.root.Fits p u.header u.header.first none) &&
    checkForest p u.header u.root.stop (u.root.opens []) u.body

end Silmaril.Dwarf.Info
