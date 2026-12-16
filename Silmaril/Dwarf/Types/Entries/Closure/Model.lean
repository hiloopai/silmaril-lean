module

public import Silmaril.Dwarf.Types.Entries.Layout.Defs
public import Silmaril.Dwarf.Types.Entries.Closure.Reach

/-! # Nominal identity, incomplete types and storage children -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Entries.Closure

open Info (Target Catalog)

/-- Outer names first, including the local name. The tag distinguishes
namespaces, classes, structures, unions and typedefs. [] denotes an unnamed type. -/
abbrev Label := List (Nat × String)

/-- Lexical type qualification only. No lookup, shadowing or binding resolution. -/
def qualifier? (c : Context) (d : Target) : Nat → Option Label
  | 0 => none
  | n + 1 => do
    let pos ← d.die.parent
    if pos == d.owner.root.pos then return []
    let p ← (Info.select "type scope" d.owner.entries (·.pos == pos)).toOption
    guard (p.tag == 0x39 || (Layout.recordKind? p.tag).isSome)
    let enclosing : Target := ⟨d.owner, p⟩
    let name ← c.name? enclosing (← p.attribute 0x03)
    guard (!name.isEmpty)
    return (← qualifier? c enclosing n) ++ [(p.tag, name)]

def label? (c : Context) (d : Target) : Option Label := do
  let some a := d.die.attribute 0x03 | return []
  let name ← c.name? d a
  guard (!name.isEmpty)
  return (← qualifier? c d d.owner.entries.length) ++ [(d.die.tag, name)]

/-- Only explicit, named, childless record declarations without a claimed
size, signature, specification or alignment can supply incomplete terminals. -/
def declaration? (d : Target) : Option RecordKind := do
  let k ← Layout.recordKind? d.die.tag
  guard (!d.die.children && permits d [0x3c] && (d.die.attribute 0x03).isSome)
  let a ← d.die.attribute 0x3c
  guard ((a.form == 0x19 || a.form == 0x0c) && a.value == .unsigned 1)
  return k

def modifier? : Nat → Option Modifier
  | 0x16 => some .typedef
  | 0x26 => some .const
  | 0x35 => some .volatile
  | 0x37 => some .restrict
  | _ => none

/-- Guess which nodes belong after the sized prefix. Every guess is checked.
A pointer stops the search even if it points to an incomplete declaration. -/
def incomplete (cat : Catalog) : Nat → Target → Bool
  | 0, _ => false
  | n + 1, d =>
    (declaration? d).isSome || ((modifier? d.die.tag).isSome &&
      (referent? cat d).any (incomplete cat n))

def arrange (cat : Catalog) (ds : List Target) : List Target :=
  let test := incomplete cat ds.length
  ds.filter (fun d => !test d) ++ ds.filter test

/-- Automatic order for all roots together. Shared referents keep one identity. -/
def plan (cat : Catalog) (roots : List Target) : Option (List Target) :=
  let ds := discover cat roots
  (schedule cat ds.length ds).map (arrange cat)

/-- Remove only nested record and typedef definitions. Every remaining child
must pass the existing base or member checks at its storage ordinal. -/
def parts (d : Target) : List Target :=
  (children d).filter fun x => x.die.tag != 0x16 && (Layout.recordKind? x.die.tag).isNone

/-- Sized nodes retain all existing layout evidence. The suffix has no alignment
or storage. Its nodes are declarations and modifiers of unsized referents. -/
structure Storage where
  sized : Layout.Table := ⟨#[]⟩
  unsized : Array Shape := #[]
  deriving Repr, DecidableEq

def Storage.graph (s : Storage) : Graph :=
  { types := s.sized.graph.types ++ s.unsized }

def Storage.Opaque (s : Storage) (c : Context) (d : Target) : Shape → Prop
  | .declaration k => declaration? d = some k
  | .modified q none j => modifier? d.die.tag = some q ∧
    d.die.children = false ∧ permits d [0x49] ∧
    c.type? d = some (some j) ∧ s.sized.nodes.size ≤ j
  | _ => False

instance (s : Storage) (c d shape) : Decidable (s.Opaque c d shape) := by
  cases shape <;> unfold Storage.Opaque <;> try infer_instance
  rename_i q size id
  cases size <;> infer_instance

/-- Placement uses the original child, unit and bit origin. A nested declaration
never consumes an ordinal. Unrecognized non-storage children fail this check. -/
def Record (t : Layout.Table) (c : Context) (d : Target) (n : Layout.Node)
    (k : RecordKind) (b : Nat) (members : List Member) : Prop :=
  Layout.recordKind? d.die.tag = some k ∧ Layout.recordAttrs d ∧
  constant? d 0x0b = some (some b) ∧ members = n.slots.map Layout.Slot.member ∧
  n.alignment.Reports d (t.fallback n.shape n.slots) ∧ n.alignment.bytes ∣ b ∧
  (parts d).length = n.slots.length ∧
  ∀ j : Fin n.slots.length, ∃ x ∈ (parts d)[j.val]?.toList,
    n.slots[j.val].Describes c t x k b n.alignment.bytes
  deriving Decidable

def Sized (t : Layout.Table) (c : Context) (d : Target) (n : Layout.Node) : Prop :=
  match n.shape with
  | .record k b ms => Record t c d n k b ms
  | _ => n.Describes c t d

instance (t c d n) : Decidable (Sized t c d n) := by
  rcases n with ⟨sh, al, fs⟩; cases sh <;> unfold Sized <;> infer_instance

/-- Each present pointer target is an original DIE link, even across a cycle. -/
def PointerLink (c : Context) (d : Target) : Shape → Prop
  | .pointer _ target => c.type? d = some target
  | _ => True

instance (c d shape) : Decidable (PointerLink c d shape) := by
  cases shape <;> unfold PointerLink <;> infer_instance

def Storage.Evidence (s : Storage) (c : Context) (d : Target) (shape : Shape) :
    Option Layout.Node → Prop
  | some n => n.shape = shape ∧ Sized s.sized c d n
  | none => shape.bytes = none ∧ s.Opaque c d shape

instance (s : Storage) (c d shape n) : Decidable (s.Evidence c d shape n) := by
  cases n <;> unfold Storage.Evidence <;> infer_instance

def Storage.Describes (s : Storage) (c : Context) (d : Target) (i : Nat) : Prop :=
  ∃ shape ∈ (s.graph.lookup i).toList, PointerLink c d shape ∧
    s.Evidence c d shape s.sized.nodes[i]?
  deriving Decidable

/-- A compiler fact is required even for an incomplete declaration. The inner
option expresses known absence of storage, distinct from a missing fact. -/
structure Fact where
  label : Label
  requirements : Option (Nat × List Layout.Requirement)
  deriving Repr, DecidableEq

structure Compiler where
  shapes : ABI
  facts : Nat → Option Fact

structure Table where
  targets : Array Target
  labels : Array Label
  storage : Storage
  deriving Repr, DecidableEq

def Table.graph (t : Table) : Graph := t.storage.graph

def Table.fact? (t : Table) (i : Nat) : Option Fact := do
  let label ← t.labels[i]?
  let requirements := t.storage.sized.nodes[i]?.map fun n =>
    (n.alignment.bytes, n.slots.map Layout.Slot.requirement)
  return ⟨label, requirements⟩

def Table.id? (t : Table) (d : Target) : Option Nat :=
  t.targets.findIdx? (fun x => decide (x = d))

/-- Recheck evidence at the original DIE, including coverage of every present
type attribute and the order and placement of storage children. -/
def Table.Describes (t : Table) (c : Context) : Prop :=
  c.targets = t.targets ∧ t.targets.size = t.graph.types.size ∧
  t.targets.size = t.labels.size ∧
  (t.targets.toList.map fun d => (d.owner.header.id, d.die.pos)).Nodup ∧
  t.graph.Valid ∧ ∀ i : Fin t.targets.size,
    let d := t.targets[i.val]
    d.owner ∈ c.catalog.units ∧ d.die ∈ d.owner.entries ∧
    (∀ x ∈ sources d, (c.type? x).isSome) ∧
    label? c d = t.labels[i.val]? ∧ t.storage.Describes c d i.val
  deriving Decidable

/-- Exact compiler agreement, with an injective ID mapping on the whole closure. -/
def Table.Agrees (t : Table) (key : Nat → Nat) (ir : Compiler) : Prop :=
  t.graph.Agrees key ir.shapes ∧ ((List.range t.targets.size).map key).Nodup ∧
  ∀ i : Fin t.targets.size, ∃ f ∈ (t.fact? i.val).toList, ir.facts (key i.val) = some f
  deriving Decidable

end Silmaril.Dwarf.Types.Entries.Closure
