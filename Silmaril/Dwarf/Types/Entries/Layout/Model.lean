module

public import Silmaril.Dwarf.Types.Entries.Layout.Alignment

/-! # An ordered subobject model for static DWARF records -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Entries.Layout

inductive Access where
  | publicAccess | protectedAccess | privateAccess
  deriving Repr, DecidableEq

/-- DWARF 4 §§5.5.3, 5.5.6 and DWARF 5 §§5.7.3, 5.7.6. -/
def access? (parent : RecordKind) (d : Info.Target) : Option Access := do
  match ← constant? d 0x32 with
  | none => return if parent = .classType then .privateAccess else .publicAccess
  | some 1 => return .publicAccess
  | some 2 => return .protectedAccess
  | some 3 => return .privateAccess
  | _ => none

inductive Role where
  | base | field
  deriving Repr, DecidableEq

/-- Base subobjects occupy anonymous storage in the original graph. The role is
mandatory in the extended model, so anonymous members cannot impersonate bases. -/
structure Slot where
  member : Member
  role : Role
  access : Access
  alignment : Option Alignment
  deriving Repr, DecidableEq

structure Node where
  shape : Shape
  alignment : Alignment
  slots : List Slot
  deriving Repr, DecidableEq

/-- Dense IDs in storage dependency order. Pointer targets may point forward. -/
structure Table where
  nodes : Array Node
  deriving Repr, DecidableEq

def Table.graph (t : Table) : Graph := { types := t.nodes.map Node.shape }

def Table.align? (t : Table) (i : Nat) : Option Nat :=
  t.nodes[i]?.map fun n => n.alignment.bytes

/-- Conservative candidate for an omitted alignment. A bit field contributes its
type's alignment to this heuristic, but has no byte address requirement of its own. -/
def Table.fallback (t : Table) (s : Shape) (slots : List Slot) : Nat :=
  match s with
  | .base _ b | .pointer b _ => b
  | .modified _ _ i | .arrayType _ _ i => (t.align? i).getD 0
  | .record .. => slots.foldl (fun acc f =>
      max acc ((f.alignment.map Alignment.bytes).getD ((t.align? f.member.typeId).getD 0))) 1
  | _ => 0

/-- Independent effective alignment and access for each subobject, in DIE order.
Only bit fields lack a byte alignment. -/
structure Requirement where
  role : Role
  access : Access
  bytes : Option Nat
  deriving Repr, DecidableEq

def Slot.requirement (f : Slot) : Requirement :=
  ⟨f.role, f.access, f.alignment.map Alignment.bytes⟩

/-- The compiler supplies exact type alignment and ordered requirements, even
when a producer omitted DW_AT_alignment. None means missing compiler facts. -/
structure Compiler where
  shapes : ABI
  requirements : Nat → Option (Nat × List Requirement)

def Table.Matches (t : Table) (key : Nat → Nat) (ir : Compiler) : Prop :=
  ∀ i : Fin t.nodes.size,
    let n := t.nodes[i.val]
    ir.requirements (key i.val) = some (n.alignment.bytes, n.slots.map Slot.requirement)
  deriving Decidable

/-- Remove attributes handled separately before reusing the smaller Entries profile. -/
def without (d : Info.Target) (codes : List Nat) : Info.Target :=
  { d with die.attrs := d.die.attrs.filter fun a => !codes.contains a.name }

def recordKind? : Nat → Option RecordKind
  | 0x02 => some .classType
  | 0x13 => some .structureType
  | 0x17 => some .unionType
  | _ => none

/-- Passing conventions do not affect the storage projection. Accept only
the v5 normal, pass-by-reference and pass-by-value constants when present. -/
def recordAttrs (d : Info.Target) : Bool :=
  permits d [0x0b, 0x88, 0x36] &&
    match constant? d 0x36 with
    | some none => true
    | some (some n) => version d == 5 && [1, 4, 5].contains n
    | none => false

def isBase : Shape → Bool
  | .record .classType .. | .record .structureType .. => true
  | _ => false

def baseAttrs (d : Info.Target) : Bool :=
  d.die.tag == 0x1c && !d.die.children && permits d [0x49, 0x38, 0x32, 0x4c] &&
    (d.die.attribute 0x03).isNone &&
    (constant? d 0x4c == some none || constant? d 0x4c == some (some 0))

/-- The declared role determines the coordinate system. Inheritance requires
an explicit byte displacement, a complete non-union base and no virtuality. -/
def Slot.Placed (f : Slot) (c : Context) (d : Info.Target) (parent : RecordKind)
    (bytes : Nat) (target : Node) (size : Nat) : Prop :=
  match f.role with
  | .base => baseAttrs d ∧ parent ≠ .unionType ∧ isBase target.shape ∧
    ∃ off ∈ (constant? d 0x38).join.toList,
      f.member = ⟨none, f.member.typeId, 8 * off, 8 * size, false⟩
  | .field => ∃ a ∈ (c.attributes? (without d [0x32, 0x88])).toList,
      a.Places (version d) c.origin bytes size f.member

local instance (b : Legacy) (o s) : Decidable (b.Placed o s) := by
  cases o <;> unfold Legacy.Placed <;> infer_instance

local instance (a : MemberAttrs) (s) : Decidable (a.Start s) := by
  unfold MemberAttrs.Start; split <;> infer_instance

local instance (a : MemberAttrs) (v o b n m) : Decidable (a.Places v o b n m) := by
  unfold MemberAttrs.Places; split <;> first | infer_instance | split <;> infer_instance

instance (f : Slot) (c d k b target size) : Decidable (f.Placed c d k b target size) := by
  unfold Slot.Placed; split <;> infer_instance

/-- A bit field is a bit range, never a byte-addressable aligned object. -/
def Slot.Aligned (f : Slot) (d : Info.Target) (parent natural : Nat) : Prop :=
  match f.alignment with
  | none => f.member.bitField = true ∧ d.die.attribute 0x88 = none
  | some a => f.member.bitField = false ∧ a.Reports d natural ∧
    Compatible parent (f.member.start / 8) a.bytes natural

instance (f : Slot) (d p n) : Decidable (f.Aligned d p n) := by
  unfold Slot.Aligned; split <;> infer_instance

def Slot.Describes (f : Slot) (c : Context) (t : Table) (d : Info.Target)
    (parent : RecordKind) (bytes align : Nat) : Prop :=
  c.type? d = some (some f.member.typeId) ∧ access? parent d = some f.access ∧
  ∃ target ∈ t.nodes[f.member.typeId]?.toList, ∃ size ∈ target.shape.bytes.toList,
    f.Placed c d parent bytes target size ∧ f.Aligned d align target.alignment.bytes
  deriving Decidable

/-- Recognized languages with a zero default lower bound in the selected edition. -/
def zeroBased (d : Info.Target) : Bool :=
  let language := (constant? ⟨d.owner, d.owner.root⟩ 0x13).join
  language.any fun l => [1, 2, 4, 12].contains l ||
    (version d == 5 && [0x19, 0x1a, 0x1d, 0x21].contains l)

/-- If supplied, the subrange's index type must resolve to a selected integer.
Its identity is not part of the contiguous storage projection. -/
def indexOK (c : Context) (t : Table) (d : Info.Target) : Bool :=
  match c.type? d with
  | some none => true
  | some (some i) => match t.graph.lookup i with
    | some (.base .unsigned _) | some (.base .signed _) => true
    | _ => false
  | none => false

/-- One zero-based dimension with either a count or an inclusive upper bound. -/
def Bounds (c : Context) (t : Table) (r : Info.Target) (count : Nat) : Prop :=
  r.die.tag = 0x21 ∧ r.die.children = false ∧ permits r [0x49, 0x22, 0x2f, 0x37] ∧
  indexOK c t r ∧
  (constant? r 0x22 = some (some 0) ∨ (constant? r 0x22 = some none ∧ zeroBased r)) ∧
  ((constant? r 0x37 = some (some count) ∧ constant? r 0x2f = some none) ∨
    (constant? r 0x37 = some none ∧ ∃ high ∈ (constant? r 0x2f).join.toList, high + 1 = count))
  deriving Decidable

/-- Exact role, order and placement for every child, with no unaccounted children. -/
def Node.Record (n : Node) (c : Context) (t : Table) (d : Info.Target)
    (kind : RecordKind) (bytes : Nat) (members : List Member) : Prop :=
  recordKind? d.die.tag = some kind ∧ recordAttrs d ∧
  constant? d 0x0b = some (some bytes) ∧ members = n.slots.map Slot.member ∧
  (children d).length = n.slots.length ∧
  ∀ j : Fin n.slots.length, ∃ x ∈ (children d)[j.val]?.toList,
    n.slots[j.val].Describes c t x kind bytes n.alignment.bytes
  deriving Decidable

def Node.Storage (n : Node) (c : Context) (t : Table) (d : Info.Target) : Shape → Prop
  | .record k b ms => n.Record c t d k b ms
  | .arrayType b count i => n.slots = [] ∧ d.die.tag = 1 ∧ permits d [0x49, 0x0b, 0x88] ∧
    c.type? d = some (some i) ∧
    (constant? d 0x0b = some none ∨ constant? d 0x0b = some (some b)) ∧
    (∃ r ∈ children d, children d = [r] ∧ Bounds c t r count) ∧
    ∃ a ∈ (t.align? i).toList, a ∣ n.alignment.bytes
  | s => n.slots = [] ∧ c.shape? t.graph (without d [0x88]) = some s ∧
    ∀ i ∈ s.dependencies, ∃ a ∈ (t.align? i).toList, a ∣ n.alignment.bytes

instance (n : Node) (c t d s) : Decidable (n.Storage c t d s) := by
  cases s <;> unfold Node.Storage <;> infer_instance

/-- Require whole-object stride compatibility as well as evidence and placement. -/
def Node.Describes (n : Node) (c : Context) (t : Table) (d : Info.Target) : Prop :=
  n.alignment.Reports d (t.fallback n.shape n.slots) ∧
  (∃ b ∈ n.shape.bytes.toList, n.alignment.bytes ∣ b) ∧ n.Storage c t d n.shape
  deriving Decidable

/-- Static consistency is independent of both the construction algorithm and the ABI. -/
def Table.Describes (t : Table) (c : Context) : Prop :=
  t.nodes.size = c.targets.size ∧
  (c.targets.toList.map fun d => (d.owner.header.id, d.die.pos)).Nodup ∧
  t.graph.Valid ∧ ∀ i : Fin t.nodes.size, ∃ d ∈ c.targets[i.val]?.toList,
    d.owner ∈ c.catalog.units ∧ d.die ∈ d.owner.entries ∧ t.nodes[i.val].Describes c t d
  deriving Decidable

end Silmaril.Dwarf.Types.Entries.Layout
